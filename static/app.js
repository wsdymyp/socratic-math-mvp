// 「数智伴学」零打字触控前端控制器：全程 ABCD 苏格拉底选择题 + 方格手写草稿画板 + 拍题/草稿图片识别 + 限时考场

let APP_STATE = null;
let currentProblemId = null;
let currentStepNumber = -1;
let stepShownTs = Date.now();

// 拍题识图弹窗状态
let selectedPhotoPresetKey = "photo_pythagoras";
let uploadedProblemDataUrl = "";

// 考场前端状态
let activeExamId = null;
let currentExamQIdx = 0;
let examLocalAnswers = {}; // { "1": { chosen_option: "B", strokes: 6, canvas_data: "", has_photo: false } }
let examSubmitting = false;

// 手写草稿画板实例
let tutorPad = null;
let examPad = null;

// 自动检测是否运行在 Android 独立 APK (file://) / GitHub Pages / 无后端服务器环境
let USE_STANDALONE_ENGINE =
  window.location.protocol === "file:" ||
  window.location.hostname.endsWith("github.io") ||
  Boolean(window.FORCE_STANDALONE_ANDROID);

async function apiGet(url) {
  if (USE_STANDALONE_ENGINE && window.LocalTutorEngine) {
    return window.LocalTutorEngine.handleApi(url, "GET");
  }
  try {
    const res = await fetch(url);
    if (!res.ok) throw new Error("HTTP " + res.status);
    return await res.json();
  } catch (e) {
    // 无 Python 后端时无缝自动切换至本地离线引擎！
    USE_STANDALONE_ENGINE = true;
    return window.LocalTutorEngine.handleApi(url, "GET");
  }
}

async function apiPost(url, payload = {}) {
  if (USE_STANDALONE_ENGINE && window.LocalTutorEngine) {
    return window.LocalTutorEngine.handleApi(url, "POST", payload);
  }
  try {
    const res = await fetch(url, {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body: JSON.stringify(payload),
    });
    if (!res.ok && res.status >= 500) throw new Error("HTTP " + res.status);
    return await res.json();
  } catch (e) {
    USE_STANDALONE_ENGINE = true;
    return window.LocalTutorEngine.handleApi(url, "POST", payload);
  }
}

function escapeHtml(str) {
  return String(str)
    .replace(/&/g, "&amp;")
    .replace(/</g, "&lt;")
    .replace(/>/g, "&gt;");
}

// ==================== KaTeX + 离线原生分式双引擎渲染 ====================

function offlineTexToHtml(tex, displayMode = false) {
  let h = escapeHtml(tex);
  for (let i = 0; i < 4; i++) {
    const next = h.replace(
      /\\frac\{([^{}]+)\}\{([^{}]+)\}/g,
      '<span class="tex-frac"><span class="num">$1</span><span class="den">$2</span></span>'
    );
    if (next === h) break;
    h = next;
  }
  h = h
    .replace(/\\sqrt\{([^{}]+)\}/g, "√($1)")
    .replace(/\^\{([^{}]+)\}/g, "<sup>$1</sup>")
    .replace(/\^([0-9a-zA-Z])/g, "<sup>$1</sup>")
    .replace(/_\{([^{}]+)\}/g, "<sub>$1</sub>")
    .replace(/_([0-9a-zA-Z])/g, "<sub>$1</sub>")
    .replace(/\\triangle\b/g, "△")
    .replace(/\\angle\b/g, "∠")
    .replace(/\\cong\b/g, "≌")
    .replace(/\\perp\b/g, "⊥")
    .replace(/\\neq\b/g, "≠")
    .replace(/\\le\b/g, "≤")
    .replace(/\\ge\b/g, "≥")
    .replace(/\\pm\b/g, "±")
    .replace(/\\times\b/g, "×")
    .replace(/\\cdot\b/g, "·")
    .replace(/\\div\b/g, "÷")
    .replace(/\\Rightarrow\b/g, "⇒")
    .replace(/\\rightarrow\b/g, "→")
    .replace(/\\circ\b/g, "°")
    .replace(/\\%/g, "%")
    .replace(/\\text\{([^{}]+)\}/g, "$1")
    .replace(/\\\\/g, "<br/>");
  return `<span class="${displayMode ? "offline-math-block" : "offline-math"}">${h}</span>`;
}

function renderSingleTex(tex, displayMode) {
  if (window.katex && typeof window.katex.renderToString === "function") {
    try {
      return window.katex.renderToString(tex, {
        displayMode,
        throwOnError: false,
        strict: false,
      });
    } catch (e) {
      return offlineTexToHtml(tex, displayMode);
    }
  }
  return offlineTexToHtml(tex, displayMode);
}

function formatMathAndMarkdown(rawText) {
  if (!rawText) return "";
  const placeholders = [];
  let working = String(rawText);

  working = working.replace(/\$\$([\s\S]+?)\$\$/g, (_, tex) => {
    const token = `@@MATH_BLOCK_${placeholders.length}@@`;
    placeholders.push(renderSingleTex(tex.trim(), true));
    return token;
  });

  working = working.replace(/\$([^\$\n]+?)\$/g, (_, tex) => {
    const token = `@@MATH_INLINE_${placeholders.length}@@`;
    placeholders.push(renderSingleTex(tex.trim(), false));
    return token;
  });

  let safe = escapeHtml(working);
  safe = safe.replace(/\*\*(.+?)\*\*/g, "<strong>$1</strong>");
  safe = safe.replace(/`([^`]+)`/g, "<code>$1</code>");
  safe = safe.replace(/\n/g, "<br/>");

  placeholders.forEach((renderedHtml, idx) => {
    safe = safe
      .replace(`@@MATH_BLOCK_${idx}@@`, renderedHtml)
      .replace(`@@MATH_INLINE_${idx}@@`, renderedHtml);
  });
  return safe;
}

window.__onKatexReady = () => {
  if (APP_STATE) renderAll(APP_STATE);
};

// ==================== iPad 风格触控手写草稿画板组件 ====================

class HandwritingPad {
  constructor(canvasEl, onStrokeChange) {
    this.canvas = canvasEl;
    this.ctx = canvasEl.getContext("2d");
    this.onStrokeChange = onStrokeChange || (() => {});
    this.drawing = false;
    this.color = "#1e3a8a";
    this.lineWidth = 2.6;
    this.isEraser = false;
    this.strokesCount = 0;
    this.historySnapshots = [];
    this.activeSampleId = null;
    this.hasUploadedImage = false;
    this._bindEvents();
  }

  _getPos(e) {
    const rect = this.canvas.getBoundingClientRect();
    const scaleX = this.canvas.width / rect.width;
    const scaleY = this.canvas.height / rect.height;
    const clientX = e.touches ? e.touches[0].clientX : e.clientX;
    const clientY = e.touches ? e.touches[0].clientY : e.clientY;
    return {
      x: (clientX - rect.left) * scaleX,
      y: (clientY - rect.top) * scaleY,
    };
  }

  _saveSnapshot() {
    if (this.historySnapshots.length > 15) this.historySnapshots.shift();
    this.historySnapshots.push(
      this.ctx.getImageData(0, 0, this.canvas.width, this.canvas.height)
    );
  }

  _bindEvents() {
    const start = (e) => {
      e.preventDefault();
      this._saveSnapshot();
      this.drawing = true;
      this.activeSampleId = null;
      const p = this._getPos(e);
      this.ctx.beginPath();
      this.ctx.moveTo(p.x, p.y);
    };

    const move = (e) => {
      if (!this.drawing) return;
      e.preventDefault();
      const p = this._getPos(e);
      this.ctx.save();
      if (this.isEraser) {
        this.ctx.globalCompositeOperation = "destination-out";
        this.ctx.lineWidth = 18;
      } else {
        this.ctx.globalCompositeOperation = "source-over";
        this.ctx.strokeStyle = this.color;
        this.ctx.lineWidth = this.lineWidth;
      }
      this.ctx.lineCap = "round";
      this.ctx.lineJoin = "round";
      this.ctx.lineTo(p.x, p.y);
      this.ctx.stroke();
      this.ctx.restore();
    };

    const end = () => {
      if (!this.drawing) return;
      this.drawing = false;
      if (!this.isEraser) {
        this.strokesCount += 1;
        this.onStrokeChange(this.strokesCount);
      }
    };

    this.canvas.addEventListener("mousedown", start);
    this.canvas.addEventListener("mousemove", move);
    window.addEventListener("mouseup", end);

    this.canvas.addEventListener("touchstart", start, { passive: false });
    this.canvas.addEventListener("touchmove", move, { passive: false });
    this.canvas.addEventListener("touchend", end);
  }

  undo() {
    if (!this.historySnapshots.length) return;
    const snap = this.historySnapshots.pop();
    this.ctx.putImageData(snap, 0, 0);
    this.strokesCount = Math.max(0, this.strokesCount - 1);
    this.onStrokeChange(this.strokesCount);
  }

  clear() {
    this.ctx.clearRect(0, 0, this.canvas.width, this.canvas.height);
    this.strokesCount = 0;
    this.historySnapshots = [];
    this.activeSampleId = null;
    this.hasUploadedImage = false;
    this.onStrokeChange(0);
  }

  drawSimulatedHandwriting(sampleId, lines) {
    this.clear();
    this.activeSampleId = sampleId;
    this.strokesCount = lines.length * 4;
    this.ctx.save();
    this.ctx.font = 'italic 21px "Comic Sans MS", "Bradley Hand", "KaiTi", cursive, serif';
    this.ctx.fillStyle = "#1e3a8a";
    lines.forEach((ln, idx) => {
      const y = 42 + idx * 44;
      const jitterX = 28 + (idx % 2) * 6;
      this.ctx.save();
      this.ctx.translate(jitterX, y);
      this.ctx.rotate((idx % 2 === 0 ? -0.012 : 0.01));
      this.ctx.fillText(`(${idx + 1})  ${ln}`, 0, 0);
      this.ctx.restore();
    });
    this.ctx.restore();
    this.onStrokeChange(this.strokesCount);
  }

  drawImageFile(file, callback) {
    const reader = new FileReader();
    reader.onload = (ev) => {
      const img = new Image();
      img.onload = () => {
        this.clear();
        this.hasUploadedImage = true;
        this.strokesCount = 6;
        const ratio = Math.min(
          this.canvas.width / img.width,
          this.canvas.height / img.height
        );
        const w = img.width * ratio;
        const h = img.height * ratio;
        this.ctx.drawImage(
          img,
          (this.canvas.width - w) / 2,
          (this.canvas.height - h) / 2,
          w,
          h
        );
        this.onStrokeChange(this.strokesCount);
        if (callback) callback(ev.target.result);
      };
      img.src = ev.target.result;
    };
    reader.readAsDataURL(file);
  }

  toDataURL() {
    return this.canvas.toDataURL("image/png");
  }
}

// ==================== 计时器（ABCD 防盲猜审题保护 & 考场倒计时） ====================

function getStepElapsedSec() {
  return Math.max(0, (Date.now() - stepShownTs) / 1000);
}

function updateTimersTick() {
  if (!APP_STATE) return;

  const ex = APP_STATE.active_exam;
  if (ex && ex.status === "in_progress") {
    const nowSec = Date.now() / 1000;
    const elapsedExam = Math.max(0, Math.floor(nowSec - ex.started_at));
    const remain = Math.max(0, ex.duration_sec - elapsedExam);
    const mm = String(Math.floor(remain / 60)).padStart(2, "0");
    const ss = String(remain % 60).padStart(2, "0");
    const clockEl = document.getElementById("examCountdownClock");
    if (clockEl) clockEl.textContent = `${mm}:${ss}`;
    document.getElementById("thinkTimerBadge").textContent = `⏱️ 考试剩余 ${mm}:${ss}`;
    if (remain <= 0 && !examSubmitting) {
      submitExamNow();
    }
    return;
  }

  const sec = Math.floor(getStepElapsedSec());
  const antiRush = Number(APP_STATE.parent_config.anti_rush_seconds || 0);
  const badge = document.getElementById("thinkTimerBadge");
  if (!APP_STATE.session.main_solved && antiRush > 0 && sec < antiRush) {
    badge.className = "think-timer cooldown";
    badge.textContent = `⏳ 选项审题保护 ${sec}s / ${antiRush}s`;
  } else {
    badge.className = "think-timer";
    badge.textContent = `⏱️ 本步思考 ${sec}s`;
  }
}

// ==================== 核心渲染函数 ====================

function renderAll(state) {
  APP_STATE = state;

  document.getElementById("llmStatusDot").className = state.llm_enabled
    ? "dot-on"
    : "dot-off";
  document.getElementById("activeGuardrailBadge").textContent =
    state.parent_config.grade_guardrail;

  const examZone = document.getElementById("studentExamZone");
  const tutorZone = document.getElementById("studentTutorZone");
  const modeBadge = document.getElementById("studentModeBadge");
  const lockTag = document.getElementById("studentLockTag");

  if (state.active_exam) {
    examZone.classList.remove("hidden");
    tutorZone.classList.add("hidden");
    if (state.active_exam.status === "in_progress") {
      modeBadge.textContent = "📝 孩子限时闭卷考场（手写草稿 + ABCD）";
      modeBadge.style.background = "#d97706";
      lockTag.textContent = "🔐 考场纪律：苏格拉底引导已封存";
    } else {
      modeBadge.textContent = "📊 考后诊断与错题 ABCD 订正";
      modeBadge.style.background = "#059669";
      lockTag.textContent = "✅ 已完成自动阅卷与 BKT 同步";
    }
    renderStudentExamZone(state.active_exam);
  } else {
    examZone.classList.add("hidden");
    tutorZone.classList.remove("hidden");
    modeBadge.textContent = "🎓 孩子触控伴学端（零键盘输入）";
    modeBadge.style.background = "#1d4ed8";
    lockTag.textContent = "🛡️ ABCD 防盲猜保护已开启";
    renderStudentTutorZone(state);
  }

  renderParentDashboard(state);
  updateTimersTick();
}

function renderStudentTutorZone(state) {
  const prob = state.current_problem;
  const sess = state.session;

  // 切换题目时重置画板与计时
  if (currentProblemId !== prob.id) {
    currentProblemId = prob.id;
    currentStepNumber = sess.step_idx;
    stepShownTs = Date.now();
    if (tutorPad) tutorPad.clear();
    document.getElementById("draftOcrResultBox").classList.add("hidden");
  } else if (currentStepNumber !== sess.step_idx) {
    currentStepNumber = sess.step_idx;
    stepShownTs = Date.now();
  }

  document.getElementById("problemGradeTag").textContent = prob.grade_tag;
  document.getElementById("problemStemText").innerHTML = formatMathAndMarkdown(
    prob.stem
  );

  const delBtn = document.getElementById("btnDeleteCustomProb");
  if (prob.is_custom) delBtn.classList.remove("hidden");
  else delBtn.classList.add("hidden");

  const sel = document.getElementById("problemSelect");
  sel.innerHTML = "";
  state.problems_catalog.forEach((p) => {
    const opt = document.createElement("option");
    opt.value = p.id;
    opt.textContent = `${p.is_custom ? "📸 [拍题]" : "📚 [母题]"} ${p.title}`;
    if (p.id === prob.id) opt.selected = true;
    sel.appendChild(opt);
  });

  // 动态台阶进度条
  const ladderEl = document.getElementById("dynamicLadderSteps");
  ladderEl.innerHTML = "";
  (prob.step_labels || []).forEach((label, idx) => {
    const d = document.createElement("div");
    const cls =
      sess.main_solved || idx < sess.step_idx
        ? "l-step done"
        : idx === sess.step_idx
        ? "l-step current"
        : "l-step";
    d.className = cls;
    d.textContent = sess.main_solved || idx < sess.step_idx ? `✅ ${label}` : label;
    ladderEl.appendChild(d);
  });

  const depBadge = document.getElementById("hintDependencyBadge");
  if (sess.total_wrong_clicks === 0) {
    depBadge.textContent = "零错选推进中（BKT 掌握权重 100%）";
    depBadge.style.background = "#ecfdf5";
    depBadge.style.color = "#047857";
  } else if (sess.total_wrong_clicks === 1) {
    depBadge.textContent = "误选 1 次经启发纠正（掌握权重良好）";
    depBadge.style.background = "#eff6ff";
    depBadge.style.color = "#1d4ed8";
  } else {
    depBadge.textContent = `累计误选 ${sess.total_wrong_clicks} 次（已记入复练池，必做变式验真）`;
    depBadge.style.background = "#fef2f2";
    depBadge.style.color = "#b91c1c";
  }

  // 已完成台阶历史轨迹
  const trailEl = document.getElementById("completedStepsTrail");
  trailEl.innerHTML = "";
  (sess.completed_history || []).forEach((h) => {
    const item = document.createElement("div");
    item.className = "trail-item";
    item.innerHTML = `<strong>✅ ${escapeHtml(h.stage)}（已选 ${h.chosen_key}）</strong>：${formatMathAndMarkdown(h.chosen_tex)}`;
    trailEl.appendChild(item);
  });

  // 当前苏格拉底 A/B/C/D 选择题卡片
  const stepContainer = document.getElementById("activeStepContainer");
  if (!sess.main_solved && sess.current_step) {
    stepContainer.classList.remove("hidden");
    const st = sess.current_step;
    document.getElementById("curStagePill").textContent = `🧭 ${st.stage}`;
    document.getElementById("curPromptTex").innerHTML = formatMathAndMarkdown(
      st.prompt_tex
    );

    const grid = document.getElementById("socraticOptionsGrid");
    grid.innerHTML = "";
    const wrongSet = new Set(sess.wrong_keys_current_step || []);
    st.options.forEach((opt) => {
      const isWrong = wrongSet.has(opt.key);
      const btn = document.createElement("button");
      btn.type = "button";
      btn.className = `mcq-opt-btn ${isWrong ? "opt-wrong" : ""}`;
      btn.disabled = isWrong;
      btn.innerHTML = `
        <span class="opt-letter">${opt.key}</span>
        <span class="opt-tex-body">${formatMathAndMarkdown(opt.tex)}</span>
      `;
      btn.onclick = async () => {
        const strokes = tutorPad ? tutorPad.strokesCount : 0;
        const res = await apiPost("/api/tutor/choose_option", {
          option_key: opt.key,
          step_elapsed_sec: getStepElapsedSec(),
          draft_strokes: strokes,
        });
        if (res.state) renderAll(res.state);
      };
      grid.appendChild(btn);
    });
  } else {
    stepContainer.classList.add("hidden");
  }

  // 诊断反馈横幅
  const fbEl = document.getElementById("socraticFeedbackBanner");
  if (sess.main_solved) {
    fbEl.className = "feedback-banner fb-correct";
    fbEl.classList.remove("hidden");
    fbEl.innerHTML = `🎉 <strong>母题苏格拉底台阶全部通关！</strong><br/>完整解析小结：${formatMathAndMarkdown(prob.explanation_tex)}`;
  } else if (sess.last_feedback) {
    const fb = sess.last_feedback;
    const cls =
      fb.type === "guard"
        ? "fb-guard"
        : fb.type === "wrong"
        ? "fb-wrong"
        : "fb-correct";
    fbEl.className = `feedback-banner ${cls}`;
    fbEl.classList.remove("hidden");
    const dimTag = fb.error_dim
      ? ` <span style="font-weight:800;">[精准定位错因：${escapeHtml(fb.error_dim)}]</span>`
      : "";
    fbEl.innerHTML = formatMathAndMarkdown(fb.tex) + dimTag;
  } else {
    fbEl.classList.add("hidden");
  }

  // 同构变式 A/B/C/D 验真区
  const vBox = document.getElementById("variantBox");
  if (sess.variant_unlocked && prob.variant) {
    vBox.classList.remove("hidden");
    document.getElementById("variantStemText").innerHTML = formatMathAndMarkdown(
      prob.variant.stem
    );
    const vGrid = document.getElementById("variantOptionsGrid");
    vGrid.innerHTML = "";
    prob.variant.options.forEach((opt) => {
      let extraCls = "";
      if (sess.variant_completed) {
        if (opt.key === prob.variant.correct_option) extraCls = "opt-correct";
        else if (opt.key === sess.variant_chosen_key) extraCls = "opt-wrong";
      }
      const btn = document.createElement("button");
      btn.type = "button";
      btn.className = `mcq-opt-btn ${extraCls}`;
      btn.disabled = sess.variant_completed;
      btn.innerHTML = `
        <span class="opt-letter">${opt.key}</span>
        <span class="opt-tex-body">${formatMathAndMarkdown(opt.tex)}</span>
      `;
      btn.onclick = async () => {
        const res = await apiPost("/api/tutor/choose_variant", {
          option_key: opt.key,
          draft_strokes: tutorPad ? tutorPad.strokesCount : 0,
        });
        if (res.state) renderAll(res.state);
      };
      vGrid.appendChild(btn);
    });

    const vBadge = document.getElementById("variantStatusBadge");
    const vFb = document.getElementById("variantFeedbackBanner");
    if (!sess.variant_completed) {
      vBadge.textContent = "请点选 A/B/C/D";
      vBadge.style.background = "#d97706";
      vFb.classList.add("hidden");
    } else {
      vBadge.textContent = sess.variant_passed ? "🏆 真掌握已认证" : "⚠️ 伪掌握已锁入复练池";
      vBadge.style.background = sess.variant_passed ? "#059669" : "#dc2626";
      vFb.className = `feedback-banner ${sess.variant_passed ? "fb-correct" : "fb-wrong"}`;
      vFb.classList.remove("hidden");
      vFb.innerHTML = formatMathAndMarkdown(sess.variant_feedback || "");
    }
  } else {
    vBox.classList.add("hidden");
  }

  // 仿真手写草稿样张按钮 & 草稿 OCR 结果区
  const hwBtns = document.getElementById("handwritingSampleBtns");
  hwBtns.innerHTML = "";
  (prob.handwriting_samples || []).forEach((sp) => {
    const b = document.createElement("button");
    b.type = "button";
    b.className = "probe-chip";
    b.textContent = sp.label;
    b.onclick = async () => {
      if (tutorPad) {
        tutorPad.drawSimulatedHandwriting(sp.id, sp.ink_lines);
      }
      const res = await apiPost("/api/vision/recognize_draft", {
        sample_id: sp.id,
        stroke_count: sp.ink_lines.length * 4,
      });
      if (res.state) renderAll(res.state);
    };
    hwBtns.appendChild(b);
  });

  const ocrBox = document.getElementById("draftOcrResultBox");
  const dRep = sess.last_draft_report;
  if (dRep) {
    ocrBox.classList.remove("hidden");
    let badgesHtml = "";
    if (dRep.step_reports && dRep.step_reports.length) {
      badgesHtml =
        `<div class="draft-step-badges" style="margin-bottom:6px;">` +
        dRep.step_reports
          .map((sr) =>
            sr.valid
              ? `<span class="step-badge step-ok">${formatMathAndMarkdown(`✅ 第${sr.line}行：$${sr.tex}$`)}</span>`
              : `<span class="step-badge step-err">${formatMathAndMarkdown(`❌ 第${sr.line}行（$${sr.tex}$）：${sr.error_type}`)}</span>`
          )
          .join("") +
        `</div>`;
    }
    ocrBox.innerHTML = badgesHtml + `<div>${formatMathAndMarkdown(dRep.message)}</div>`;
  } else {
    ocrBox.classList.add("hidden");
  }
}

// ==================== 孩子端考场（手写画板 + ABCD 选择题）渲染 ====================

function saveCurrentExamCanvasState() {
  if (!APP_STATE || !APP_STATE.active_exam || APP_STATE.active_exam.status !== "in_progress") return;
  const q = APP_STATE.active_exam.questions[currentExamQIdx];
  if (!q || !examPad) return;
  const key = String(q.index);
  const prev = examLocalAnswers[key] || {};
  examLocalAnswers[key] = {
    chosen_option: prev.chosen_option || "",
    strokes: Math.max(prev.strokes || 0, examPad.strokesCount),
    has_photo: prev.has_photo || examPad.hasUploadedImage,
    canvas_data: examPad.strokesCount > 0 || examPad.hasUploadedImage ? examPad.toDataURL() : "",
  };
}

function restoreExamCanvasForQuestion(qIndex) {
  if (!examPad) return;
  const saved = examLocalAnswers[String(qIndex)] || {};
  examPad.clear();
  examPad.strokesCount = saved.strokes || 0;
  examPad.hasUploadedImage = Boolean(saved.has_photo);
  document.getElementById("examStrokeBadge").textContent = `已写 ${examPad.strokesCount} 笔`;
  if (saved.canvas_data) {
    const img = new Image();
    img.onload = () => {
      examPad.ctx.drawImage(img, 0, 0);
    };
    img.src = saved.canvas_data;
  }
}

function renderStudentExamZone(exam) {
  const inProgCard = document.getElementById("examInProgressCard");
  const reportCard = document.getElementById("examReportCard");

  if (exam.exam_id !== activeExamId) {
    activeExamId = exam.exam_id;
    currentExamQIdx = 0;
    examLocalAnswers = {};
    examSubmitting = false;
    if (examPad) examPad.clear();
  }

  if (exam.status === "in_progress") {
    inProgCard.classList.remove("hidden");
    reportCard.classList.add("hidden");
    document.getElementById("examActiveTitle").textContent = exam.title;

    const total = exam.questions.length;
    if (currentExamQIdx >= total) currentExamQIdx = 0;
    const q = exam.questions[currentExamQIdx];

    const nav = document.getElementById("examQuestionNav");
    nav.innerHTML = "";
    exam.questions.forEach((item, idx) => {
      const saved = examLocalAnswers[String(item.index)] || {};
      const chosen = saved.chosen_option || "";
      const btn = document.createElement("button");
      btn.className = `q-nav-pill ${idx === currentExamQIdx ? "active" : chosen ? "answered" : ""}`;
      btn.textContent = chosen ? `第 ${item.index} 题 (${chosen})` : `第 ${item.index} 题`;
      btn.onclick = () => {
        saveCurrentExamCanvasState();
        currentExamQIdx = idx;
        renderStudentExamZone(exam);
        restoreExamCanvasForQuestion(exam.questions[idx].index);
      };
      nav.appendChild(btn);
    });

    document.getElementById("examQIndexLabel").textContent = `第 ${q.index} / ${total} 题 · ${q.title}`;
    document.getElementById("examQKpLabel").textContent = `考点：${q.kp_name}`;
    document.getElementById("examQStemBox").innerHTML = formatMathAndMarkdown(q.stem);

    const curSaved = examLocalAnswers[String(q.index)] || {};
    const optGrid = document.getElementById("examOptionsGrid");
    optGrid.innerHTML = "";
    q.options.forEach((opt) => {
      const isSel = curSaved.chosen_option === opt.key;
      const btn = document.createElement("button");
      btn.type = "button";
      btn.className = `mcq-opt-btn ${isSel ? "opt-selected" : ""}`;
      btn.innerHTML = `
        <span class="opt-letter">${opt.key}</span>
        <span class="opt-tex-body">${formatMathAndMarkdown(opt.tex)}</span>
      `;
      btn.onclick = () => {
        saveCurrentExamCanvasState();
        examLocalAnswers[String(q.index)] = Object.assign(
          examLocalAnswers[String(q.index)] || {},
          { chosen_option: opt.key }
        );
        renderStudentExamZone(exam);
      };
      optGrid.appendChild(btn);
    });

    document.getElementById("btnExamPrev").disabled = currentExamQIdx === 0;
    document.getElementById("btnExamNext").disabled = currentExamQIdx >= total - 1;
  } else {
    inProgCard.classList.add("hidden");
    reportCard.classList.remove("hidden");
    const rep = exam.report;
    const scoreColor = rep.score >= 80 ? "#059669" : rep.score >= 60 ? "#d97706" : "#dc2626";
    document.getElementById("examReportHero").innerHTML = `
      <div>
        <div style="font-size:12px;color:#475569;font-weight:700;">📊 限时闭卷测评成绩单 · ${escapeHtml(rep.title)}</div>
        <div style="font-size:14px;margin-top:4px;">
          共 <strong>${rep.total_count}</strong> 题，选对 <strong style="color:#059669">${rep.correct_count}</strong> 题，失分 <strong style="color:#dc2626">${rep.wrong_count}</strong> 题 ｜ 用时 <strong>${rep.used_sec} 秒</strong>
        </div>
        <div style="font-size:12px;color:#64748b;margin-top:3px;">
          ${
            rep.exposed_kps.length
              ? `⚠️ 暴露薄弱考点：${escapeHtml(rep.exposed_kps.join("、"))}`
              : "🏆 全部考点独立通关，BKT 掌握度已点亮绿灯！"
          }
        </div>
      </div>
      <div style="text-align:right">
        <div class="report-score-big" style="color:${scoreColor}">${rep.score} 分</div>
        <div style="font-size:11px;color:#64748b">闭卷真实摸底分</div>
      </div>
    `;

    const listEl = document.getElementById("examReportItems");
    listEl.innerHTML = "";
    rep.items.forEach((it) => {
      const div = document.createElement("div");
      div.className = `rep-item ${it.is_correct ? "" : "rep-wrong"}`;
      div.innerHTML = `
        <div class="row-between">
          <strong>第 ${it.index} 题 · ${escapeHtml(it.title)} <small style="color:#64748b">(${escapeHtml(it.kp_name)}：${it.kp_mastery_before}% → ${it.kp_mastery_after}%)</small></strong>
          <span style="font-weight:800;color:${it.is_correct ? "#059669" : "#dc2626"}">
            ${it.is_correct ? "✅ 选对" : "❌ 选错待订正"}
          </span>
        </div>
        <div style="margin:6px 0;padding:6px 10px;background:#f8fafc;border-radius:6px;">${formatMathAndMarkdown(it.stem)}</div>
        <div class="row-between" style="font-size:12.5px;">
          <span>你的选择：<strong>${escapeHtml(it.chosen_key)}</strong> (${formatMathAndMarkdown(it.chosen_tex)}) ｜ 草稿动笔 ${it.strokes} 笔 ${
            it.no_draft_warn
              ? '<strong style="color:#d97706">（⚠️ 零草稿心算/盲选风险）</strong>'
              : ""
          }</span>
          <span>正确选项：<strong style="color:#059669">${it.correct_key}</strong> (${formatMathAndMarkdown(it.correct_tex)})</span>
        </div>
        <div style="margin-top:5px;font-size:12.5px;color:#334155;">
          <strong>解析：</strong>${formatMathAndMarkdown(it.explanation_tex)}
        </div>
        ${
          it.is_correct
            ? ""
            : `<div style="margin-top:8px;text-align:right;">
                 <button class="btn-accent btn-remediate" data-pid="${it.problem_id}" style="padding:5px 12px;font-size:12px;">
                   🤖 用苏格拉底 ABCD 启发订正此错题
                 </button>
               </div>`
        }
      `;
      listEl.appendChild(div);
    });

    listEl.querySelectorAll(".btn-remediate").forEach((btn) => {
      btn.onclick = async () => {
        const res = await apiPost("/api/exam/remediate", {
          problem_id: btn.dataset.pid,
        });
        if (res.state) renderAll(res.state);
      };
    });
  }
}

async function submitExamNow() {
  if (!APP_STATE || !APP_STATE.active_exam || examSubmitting) return;
  examSubmitting = true;
  saveCurrentExamCanvasState();
  const cleanPayload = {};
  Object.entries(examLocalAnswers).forEach(([k, v]) => {
    cleanPayload[k] = {
      chosen_option: v.chosen_option || "",
      strokes: v.strokes || 0,
      has_photo: Boolean(v.has_photo),
    };
  });
  const usedSec = Math.max(
    1,
    Math.floor(Date.now() / 1000 - APP_STATE.active_exam.started_at)
  );
  const res = await apiPost("/api/exam/submit", {
    answers: cleanPayload,
    elapsed_sec: usedSec,
  });
  examSubmitting = false;
  if (res.state) renderAll(res.state);
}

// ==================== 家长端全域学情渲染 ====================

function renderParentDashboard(state) {
  document.getElementById("ctrlGradeGuardrail").value =
    state.parent_config.grade_guardrail;
  document.getElementById("ctrlTutorMode").value =
    state.parent_config.tutor_mode;
  document.getElementById("ctrlAntiRush").value = String(
    state.parent_config.anti_rush_seconds
  );

  const examBox = document.getElementById("parentExamStatusBox");
  let examHtml = "";
  if (state.active_exam && state.active_exam.status === "in_progress") {
    examHtml += `
      <div class="hist-row" style="background:#fffbeb;border-color:#fcd34d;">
        <span>⏳ <strong>正在闭卷考试中</strong>：《${escapeHtml(state.active_exam.title)}》（共 ${state.active_exam.questions.length} 题 · 限时 ${state.active_exam.duration_minutes}m）</span>
        <button class="btn-mini-danger" id="btnParentCancelExam">终止测试</button>
      </div>
    `;
  }
  if (state.exam_history && state.exam_history.length > 0) {
    state.exam_history.slice(0, 3).forEach((h) => {
      const c = h.score >= 80 ? "#059669" : h.score >= 60 ? "#d97706" : "#dc2626";
      examHtml += `
        <div class="hist-row">
          <span>📄 <strong>${escapeHtml(h.title)}</strong> <small style="color:#64748b">(${h.submitted_at} · 用时 ${h.used_sec}s)</small></span>
          <span>选对 ${h.correct_count}/${h.total_count} ｜ <strong style="color:${c}">${h.score} 分</strong></span>
        </div>
      `;
    });
  } else if (!state.active_exam) {
    examHtml = `<div style="color:#64748b;font-size:12px;">暂无测试记录。点击上方「🎯 一键下发薄弱红黄灯限时测」即可向孩子端发起手写草稿 + ABCD 闭卷摸底。</div>`;
  }
  examBox.innerHTML = examHtml;
  const cancelBtn = document.getElementById("btnParentCancelExam");
  if (cancelBtn) {
    cancelBtn.onclick = async () => {
      const res = await apiPost("/api/exam/exit");
      if (res.state) renderAll(res.state);
    };
  }

  document.getElementById(
    "kpiFocus"
  ).textContent = `${state.metrics.session_focus_minutes}/${state.parent_config.daily_limit_minutes}m`;
  document.getElementById("kpiBlindGuess").textContent =
    state.metrics.blind_guess_intercept_count;
  document.getElementById(
    "kpiDraftStrokes"
  ).textContent = `${state.metrics.draft_stroke_total} 笔`;
  document.getElementById("kpiVariantVerified").textContent =
    state.metrics.variant_verified_count + state.metrics.exams_completed_count;

  const teleBox = document.getElementById("telemetryStream");
  teleBox.innerHTML = "";
  state.telemetry_logs.forEach((ev) => {
    const item = document.createElement("div");
    item.className = `tele-item sev-${ev.severity}`;
    item.innerHTML = `
      <div class="tele-head">
        <span>[${escapeHtml(ev.category)}] ${escapeHtml(ev.title)}</span>
        <span>${ev.ts}</span>
      </div>
      <div class="tele-detail">${escapeHtml(ev.detail)}</div>
    `;
    teleBox.appendChild(item);
  });

  const bktBox = document.getElementById("bktList");
  bktBox.innerHTML = "";
  state.knowledge_graph.forEach((node) => {
    const pct = Math.round(node.mastery * 100);
    const color = pct < 50 ? "#ef4444" : pct < 78 ? "#f59e0b" : "#10b981";
    const row = document.createElement("div");
    row.className = "bkt-row";
    row.innerHTML = `
      <div class="bkt-row-top">
        <span>${escapeHtml(node.name)} <small style="color:#64748b">(${escapeHtml(node.grade)})</small></span>
        <span style="color:${color}">${pct}%</span>
      </div>
      <div class="bkt-bar-bg">
        <div class="bkt-bar-fill" style="width:${pct}%;background:${color}"></div>
      </div>
    `;
    bktBox.appendChild(row);
  });

  const traceBox = document.getElementById("prereqTraceBox");
  const traces = state.parent_briefing.prereq_traces || [];
  if (traces.length > 0) {
    traceBox.classList.remove("hidden");
    traceBox.innerHTML =
      `<strong>🔗 跨章节前置断层自动溯源：</strong><br/>` +
      traces
        .map(
          (t) =>
            `• 红灯考点《${escapeHtml(t.weak_kp)}》(${t.weak_mastery}%) → ${escapeHtml(t.action)}`
        )
        .join("<br/>");
  } else {
    traceBox.classList.add("hidden");
  }

  const errBox = document.getElementById("errorMatrixList");
  errBox.innerHTML = "";
  const entries = Object.entries(state.error_matrix);
  const maxErr = Math.max(1, ...entries.map((e) => e[1]));
  entries.forEach(([dim, cnt]) => {
    const w = Math.round((cnt / maxErr) * 100);
    const d = document.createElement("div");
    d.className = "err-row";
    d.innerHTML = `
      <div class="err-top"><span>${escapeHtml(dim)}</span><strong>${cnt} 次</strong></div>
      <div class="err-bar-bg"><div class="err-bar-fill" style="width:${w}%"></div></div>
    `;
    errBox.appendChild(d);
  });

  const ebBox = document.getElementById("ebbinghausList");
  ebBox.innerHTML = "";
  state.ebbinghaus_queue.forEach((item) => {
    const done = item.status.includes("已");
    const div = document.createElement("div");
    div.className = "eb-item";
    div.innerHTML = `
      <div class="eb-title">${escapeHtml(item.title)}</div>
      <div class="eb-sub">${escapeHtml(item.schedule_tag)} · ${escapeHtml(item.reason)}</div>
      <div style="font-size:12px;color:#334155;margin-bottom:4px;">${formatMathAndMarkdown(item.stem)}</div>
      <div class="row-between">
        <span style="color:${done ? "#059669" : "#64748b"};font-weight:600">${escapeHtml(item.status)}</span>
        ${
          done
            ? ""
            : `<button class="btn-mini-verify" data-ebid="${item.id}">📷 模拟拍照核销</button>`
        }
      </div>
    `;
    ebBox.appendChild(div);
  });
  ebBox.querySelectorAll(".btn-mini-verify").forEach((btn) => {
    btn.onclick = async () => {
      const data = await apiPost("/api/parent/verify_ebbinghaus", {
        id: btn.dataset.ebid,
      });
      if (data.state) renderAll(data.state);
    };
  });

  const br = state.parent_briefing;
  document.getElementById("parentBriefingBox").innerHTML = `
    <div><strong>① 今日专注与动笔习惯</strong>：纯净专注 <strong>${br.focus_minutes} 分钟</strong>，一次选对独立率 <strong>${br.independent_rate}%</strong>，草稿板累计演算 <strong>${state.metrics.draft_stroke_total} 笔</strong>。</div>
    <div><strong>② 靶向提分动作</strong>：ABCD 干扰项诊断显示首要错因为<strong>【${escapeHtml(br.top_error_dim)}】</strong>（${br.top_error_count} 次），已自动编入右上角《周末 15 分钟靶向清零卷》。</div>
    <div style="margin-top:4px;color:#065f46"><strong>③ 今晚正向鼓励建议</strong>：${escapeHtml(br.praise_suggestion)}</div>
  `;
}

// ==================== 拍题识图弹窗 & 组卷弹窗 ====================

function openPhotoModal() {
  if (!APP_STATE) return;
  document.getElementById("photoErrorTip").classList.add("hidden");
  uploadedProblemDataUrl = "";
  document.getElementById("photoUploadPlaceholder").classList.remove("hidden");
  document.getElementById("photoPreviewWrap").classList.add("hidden");
  document.getElementById("manualStemOverride").value = "";
  document.getElementById("manualAnsOverride").value = "";
  document.getElementById("manualTitleOverride").value = "";

  // 考点下拉
  const kpSel = document.getElementById("photoKpSelect");
  kpSel.innerHTML = "";
  APP_STATE.knowledge_graph.forEach((k) => {
    const opt = document.createElement("option");
    opt.value = k.kp_id;
    opt.textContent = `${k.name}（${k.grade}）`;
    kpSel.appendChild(opt);
  });
  const newOpt = document.createElement("option");
  newOpt.value = "__NEW_KP__";
  newOpt.textContent = "✨ + 新建考点并加入右侧 BKT 图谱";
  kpSel.appendChild(newOpt);
  document.getElementById("photoNewKpGroup").classList.add("hidden");

  // 渲染 3 张练习册实拍样张卡片
  const grid = document.getElementById("photoSamplesGrid");
  grid.innerHTML = "";
  (APP_STATE.photo_presets || []).forEach((pr, idx) => {
    if (idx === 0 && !selectedPhotoPresetKey) selectedPhotoPresetKey = pr.key;
    const card = document.createElement("div");
    card.className = `photo-sample-card ${selectedPhotoPresetKey === pr.key ? "selected" : ""}`;
    card.innerHTML = `
      <div class="photo-paper-tag">📸 练习册实拍样张 ${idx + 1} · ${escapeHtml(pr.grade_tag)}</div>
      <div class="photo-paper-body">${formatMathAndMarkdown(pr.stem)}</div>
    `;
    card.onclick = () => {
      selectedPhotoPresetKey = pr.key;
      uploadedProblemDataUrl = "";
      document.querySelectorAll(".photo-sample-card").forEach((c) => c.classList.remove("selected"));
      card.classList.add("selected");
    };
    grid.appendChild(card);
  });

  document.getElementById("photoModal").classList.remove("hidden");
}

function loadUploadedProblemFile(file) {
  if (!file) return;
  const reader = new FileReader();
  reader.onload = (ev) => {
    uploadedProblemDataUrl = ev.target.result;
    selectedPhotoPresetKey = "";
    document.querySelectorAll(".photo-sample-card").forEach((c) => c.classList.remove("selected"));
    document.getElementById("uploadedProblemImg").src = uploadedProblemDataUrl;
    document.getElementById("photoUploadPlaceholder").classList.add("hidden");
    document.getElementById("photoPreviewWrap").classList.remove("hidden");
  };
  reader.readAsDataURL(file);
}

function openExamSetupModal() {
  if (!APP_STATE) return;
  document.getElementById("examSetupError").classList.add("hidden");
  const picker = document.getElementById("examProblemPickerList");
  picker.innerHTML = "";

  const kpMap = {};
  APP_STATE.knowledge_graph.forEach((k) => {
    kpMap[k.kp_id] = k;
  });

  APP_STATE.problems_catalog.forEach((p) => {
    const kp = kpMap[p.kp_id];
    const pct = kp ? Math.round(kp.mastery * 100) : 50;
    const isWeak = pct < 75;
    const label = document.createElement("label");
    label.className = "picker-item";
    label.innerHTML = `
      <input type="checkbox" class="exam-prob-check" value="${p.id}" data-weak="${isWeak ? "1" : "0"}" ${isWeak || p.is_custom ? "checked" : ""} />
      <div class="picker-main">
        <div class="picker-title">
          ${p.is_custom ? '<span style="color:#2563eb">[拍题]</span> ' : ""}${escapeHtml(p.title)}
          <span class="grade-chip" style="margin-left:6px;">掌握度 ${pct}%</span>
        </div>
        <div class="picker-stem">${formatMathAndMarkdown(p.stem)}</div>
      </div>
    `;
    picker.appendChild(label);
  });

  document.getElementById("examModal").classList.remove("hidden");
}

// ==================== DOM 初始化与事件绑定 ====================

document.addEventListener("DOMContentLoaded", async () => {
  tutorPad = new HandwritingPad(
    document.getElementById("tutorDraftCanvas"),
    (cnt) => {
      document.getElementById("tutorStrokeBadge").textContent = `本题已动笔 ${cnt} 笔`;
    }
  );

  examPad = new HandwritingPad(
    document.getElementById("examDraftCanvas"),
    (cnt) => {
      document.getElementById("examStrokeBadge").textContent = `已写 ${cnt} 笔`;
    }
  );

  const initState = await apiGet("/api/state");
  // 安卓手机小屏默认聚焦单列“孩子伴学端”，通过底部导航栏丝滑切换
  if (window.innerWidth <= 860) {
    document.getElementById("workspace").className = "workspace student-only";
  }
  renderAll(initState);
  setInterval(updateTimersTick, 1000);

  // 安卓手机底部原生导航栏切换
  document.querySelectorAll("#mobileBottomNav .m-nav-item").forEach((item) => {
    item.onclick = () => {
      const target = item.dataset.mnav;
      if (target === "photo") {
        openPhotoModal();
        return;
      }
      if (target === "exam") {
        openExamSetupModal();
        return;
      }
      document
        .querySelectorAll("#mobileBottomNav .m-nav-item")
        .forEach((b) => b.classList.remove("active"));
      item.classList.add("active");
      const ws = document.getElementById("workspace");
      ws.className =
        target === "parent" ? "workspace parent-only" : "workspace student-only";
      window.scrollTo({ top: 0, behavior: "smooth" });
    };
  });

  // 应用内离线《周末 15 分钟靶向清零卷》预览与打印
  const paperModal = document.getElementById("paperModal");
  document.getElementById("btnOpenWeeklyPaper").onclick = () => {
    if (!APP_STATE) return;
    const weakNodes = [...APP_STATE.knowledge_graph]
      .sort((a, b) => a.mastery - b.mastery)
      .slice(0, 3)
      .map((n) => `${escapeHtml(n.name)} (${Math.round(n.mastery * 100)}%)`)
      .join("、");
    const qList = (APP_STATE.ebbinghaus_queue || []).slice(0, 4);
    const qHtml = qList
      .map(
        (it, idx) => `
        <div style="border:1px solid #cbd5e1;border-radius:8px;padding:10px 12px;margin-bottom:10px;">
          <div style="font-size:12px;color:#1d4ed8;font-weight:700;">第 ${idx + 1} 题 · 靶向考点：${escapeHtml(it.kp_name)}（${escapeHtml(it.reason)}）</div>
          <div style="font-size:14.5px;font-weight:600;margin:8px 0;">${formatMathAndMarkdown(it.stem)}</div>
          <div style="height:68px;border:1px dashed #cbd5e1;border-radius:6px;padding:6px;font-size:11.5px;color:#94a3b8;">【纸质手写演算作答区】参考核对答案：${escapeHtml(String(it.answer))}</div>
        </div>`
      )
      .join("");
    document.getElementById("weeklyPaperContent").innerHTML = `
      <div style="background:#f8fafc;border:1px dashed #94a3b8;padding:10px 12px;border-radius:8px;margin-bottom:12px;font-size:12.5px;">
        <strong>📊 本周薄弱靶向节点：</strong>${weakNodes}<br/>
        <strong>🎯 首要错因提醒：</strong>重点防范【${escapeHtml(APP_STATE.parent_briefing.top_error_dim)}】，请写出完整草稿步骤！
      </div>
      ${qHtml || "<div>当前暂无待清零错题！</div>"}
    `;
    paperModal.classList.remove("hidden");
  };
  document.getElementById("btnClosePaperModal").onclick = () =>
    paperModal.classList.add("hidden");
  document.getElementById("btnPrintWeeklyPaper").onclick = () => window.print();

  // 视图切换
  document.querySelectorAll("#viewSwitcher .view-btn").forEach((btn) => {
    btn.onclick = () => {
      document
        .querySelectorAll("#viewSwitcher .view-btn")
        .forEach((b) => b.classList.remove("active"));
      btn.classList.add("active");
      const ws = document.getElementById("workspace");
      const v = btn.dataset.view;
      ws.className =
        v === "student"
          ? "workspace student-only"
          : v === "parent"
          ? "workspace parent-only"
          : "workspace split-mode";
    };
  });

  // 切换题目与删除自录题
  document.getElementById("problemSelect").onchange = async (e) => {
    const res = await apiPost("/api/problem/select", {
      problem_id: e.target.value,
    });
    if (res.state) renderAll(res.state);
  };

  document.getElementById("btnDeleteCustomProb").onclick = async () => {
    if (!APP_STATE || !APP_STATE.current_problem.is_custom) return;
    const res = await apiPost("/api/problem/delete", {
      problem_id: APP_STATE.current_problem.id,
    });
    if (res.state) renderAll(res.state);
  };

  // 手写画板工具栏
  function setPenTool(mode) {
    ["btnPenBlue", "btnPenRed", "btnEraser"].forEach((id) =>
      document.getElementById(id).classList.remove("active")
    );
    if (mode === "blue") {
      tutorPad.isEraser = false;
      tutorPad.color = "#1e3a8a";
      document.getElementById("btnPenBlue").classList.add("active");
    } else if (mode === "red") {
      tutorPad.isEraser = false;
      tutorPad.color = "#dc2626";
      document.getElementById("btnPenRed").classList.add("active");
    } else {
      tutorPad.isEraser = true;
      document.getElementById("btnEraser").classList.add("active");
    }
  }
  document.getElementById("btnPenBlue").onclick = () => setPenTool("blue");
  document.getElementById("btnPenRed").onclick = () => setPenTool("red");
  document.getElementById("btnEraser").onclick = () => setPenTool("eraser");
  document.getElementById("btnUndoStroke").onclick = () => tutorPad.undo();
  document.getElementById("btnClearCanvas").onclick = () => {
    tutorPad.clear();
    document.getElementById("draftOcrResultBox").classList.add("hidden");
  };

  document.getElementById("draftPhotoInput").onchange = (e) => {
    const file = e.target.files[0];
    if (file) {
      tutorPad.drawImageFile(file, async (dataUrl) => {
        const res = await apiPost("/api/vision/recognize_draft", {
          image_data_url: dataUrl,
          has_uploaded_image: true,
          stroke_count: tutorPad.strokesCount,
        });
        if (res.state) renderAll(res.state);
      });
    }
  };

  document.getElementById("btnRecognizeDraft").onclick = async () => {
    const res = await apiPost("/api/vision/recognize_draft", {
      sample_id: tutorPad.activeSampleId,
      stroke_count: tutorPad.strokesCount,
      has_uploaded_image: tutorPad.hasUploadedImage,
      image_data_url:
        tutorPad.strokesCount > 0 || tutorPad.hasUploadedImage
          ? tutorPad.toDataURL()
          : "",
    });
    if (res.state) renderAll(res.state);
  };

  // 拍题识图弹窗事件
  document.getElementById("btnOpenPhotoModal").onclick = openPhotoModal;
  document.getElementById("btnQuickPhotoProb").onclick = openPhotoModal;
  document.getElementById("btnClosePhotoModal").onclick = () =>
    document.getElementById("photoModal").classList.add("hidden");
  document.getElementById("btnCancelPhoto").onclick = () =>
    document.getElementById("photoModal").classList.add("hidden");

  document.getElementById("photoDropzone").onclick = () =>
    document.getElementById("problemPhotoFileInput").click();
  document.getElementById("problemPhotoFileInput").onchange = (e) =>
    loadUploadedProblemFile(e.target.files[0]);

  // 支持全局 Cmd+V / Ctrl+V 粘贴截图识题
  window.addEventListener("paste", (e) => {
    const modalOpen = !document
      .getElementById("photoModal")
      .classList.contains("hidden");
    if (!modalOpen || !e.clipboardData) return;
    for (const item of e.clipboardData.items) {
      if (item.type.startsWith("image/")) {
        loadUploadedProblemFile(item.getAsFile());
        break;
      }
    }
  });

  document.getElementById("photoKpSelect").onchange = (e) => {
    const grp = document.getElementById("photoNewKpGroup");
    if (e.target.value === "__NEW_KP__") grp.classList.remove("hidden");
    else grp.classList.add("hidden");
  };

  document.getElementById("btnConfirmPhotoOcr").onclick = async () => {
    const kpVal = document.getElementById("photoKpSelect").value;
    const stemOverride = document.getElementById("manualStemOverride").value.trim();
    const ansOverride = document.getElementById("manualAnsOverride").value.trim();
    const titleOverride = document.getElementById("manualTitleOverride").value.trim();

    const payload = {
      photo_preset: stemOverride ? "" : selectedPhotoPresetKey,
      image_data_url: uploadedProblemDataUrl,
      kp_id: kpVal === "__NEW_KP__" ? "geo_median_auxiliary" : kpVal,
      new_kp_name:
        kpVal === "__NEW_KP__"
          ? document.getElementById("photoNewKpName").value
          : "",
      stem: stemOverride,
      answer: ansOverride,
      title: titleOverride,
    };

    const res = await apiPost("/api/vision/recognize_problem", payload);
    if (!res.ok) {
      const errEl = document.getElementById("photoErrorTip");
      errEl.textContent = res.error || "拍题识图失败";
      errEl.classList.remove("hidden");
      return;
    }
    document.getElementById("photoModal").classList.add("hidden");
    currentProblemId = null;
    renderAll(res.state);
  };

  // 家长事前管控联动
  async function pushParentConfig() {
    const res = await apiPost("/api/parent/config", {
      grade_guardrail: document.getElementById("ctrlGradeGuardrail").value,
      tutor_mode: document.getElementById("ctrlTutorMode").value,
      anti_rush_seconds: Number(document.getElementById("ctrlAntiRush").value),
    });
    if (res.state) renderAll(res.state);
  }
  document.getElementById("ctrlGradeGuardrail").onchange = pushParentConfig;
  document.getElementById("ctrlTutorMode").onchange = pushParentConfig;
  document.getElementById("ctrlAntiRush").onchange = pushParentConfig;

  // 重置学情
  document.getElementById("btnResetDemo").onclick = async () => {
    currentProblemId = null;
    activeExamId = null;
    const res = await apiPost("/api/demo/reset");
    if (res.state) renderAll(res.state);
  };

  // 限时测评与考场画板事件
  document.getElementById("btnOpenExamModal").onclick = openExamSetupModal;
  document.getElementById("btnParentAssignExam").onclick = openExamSetupModal;
  document.getElementById("btnCustomPickExam").onclick = openExamSetupModal;
  document.getElementById("btnCloseExamModal").onclick = () =>
    document.getElementById("examModal").classList.add("hidden");
  document.getElementById("btnCancelExamSetup").onclick = () =>
    document.getElementById("examModal").classList.add("hidden");

  document.getElementById("btnQuickWeakExam").onclick = async () => {
    const res = await apiPost("/api/exam/assign", {
      title: "红黄灯薄弱考点闭卷限时测",
      duration_minutes: 10,
      strategy: "weak_targeted",
      use_variants: false,
    });
    if (res.state) renderAll(res.state);
  };

  document.getElementById("btnExamPickWeak").onclick = () => {
    document.querySelectorAll(".exam-prob-check").forEach((cb) => {
      cb.checked = cb.dataset.weak === "1";
    });
  };
  document.getElementById("btnExamPickAll").onclick = () => {
    document.querySelectorAll(".exam-prob-check").forEach((cb) => {
      cb.checked = true;
    });
  };
  document.getElementById("btnExamPickNone").onclick = () => {
    document.querySelectorAll(".exam-prob-check").forEach((cb) => {
      cb.checked = false;
    });
  };

  document.getElementById("btnConfirmAssignExam").onclick = async () => {
    const checkedIds = Array.from(
      document.querySelectorAll(".exam-prob-check:checked")
    ).map((cb) => cb.value);
    const errEl = document.getElementById("examSetupError");
    if (!checkedIds.length) {
      errEl.textContent = "请至少勾选 1 道测试题目！";
      errEl.classList.remove("hidden");
      return;
    }
    const res = await apiPost("/api/exam/assign", {
      title: document.getElementById("examSetupTitle").value,
      duration_minutes: Number(document.getElementById("examSetupDuration").value),
      strategy: "manual",
      problem_ids: checkedIds,
      use_variants: document.getElementById("examUseVariantsCheck").checked,
    });
    if (!res.ok) {
      errEl.textContent = res.error || "组卷失败";
      errEl.classList.remove("hidden");
      return;
    }
    document.getElementById("examModal").classList.add("hidden");
    renderAll(res.state);
  };

  document.getElementById("btnExamClearCanvas").onclick = () => {
    if (examPad) examPad.clear();
  };
  document.getElementById("examDraftFileInput").onchange = (e) => {
    const file = e.target.files[0];
    if (file && examPad) {
      examPad.drawImageFile(file);
    }
  };

  document.getElementById("btnExamPrev").onclick = () => {
    if (!APP_STATE || !APP_STATE.active_exam) return;
    saveCurrentExamCanvasState();
    if (currentExamQIdx > 0) {
      currentExamQIdx--;
      renderStudentExamZone(APP_STATE.active_exam);
      restoreExamCanvasForQuestion(
        APP_STATE.active_exam.questions[currentExamQIdx].index
      );
    }
  };
  document.getElementById("btnExamNext").onclick = () => {
    if (!APP_STATE || !APP_STATE.active_exam) return;
    saveCurrentExamCanvasState();
    if (currentExamQIdx < APP_STATE.active_exam.questions.length - 1) {
      currentExamQIdx++;
      renderStudentExamZone(APP_STATE.active_exam);
      restoreExamCanvasForQuestion(
        APP_STATE.active_exam.questions[currentExamQIdx].index
      );
    }
  };

  document.getElementById("btnSubmitExamPaper").onclick = () => submitExamNow();
  document.getElementById("btnExitExamView").onclick = async () => {
    const res = await apiPost("/api/exam/exit");
    if (res.state) renderAll(res.state);
  };

  // 多模态大模型 API 配置弹窗
  const llmModal = document.getElementById("llmModal");
  document.getElementById("btnOpenLlmModal").onclick = () => {
    document.getElementById("llmEnabledCheck").checked = APP_STATE.llm_enabled;
    document.getElementById("llmBaseUrlInput").value =
      APP_STATE.llm_base_url ||
      "https://generativelanguage.googleapis.com/v1beta/openai";
    document.getElementById("llmModelInput").value =
      APP_STATE.llm_model || "gemini-2.5-flash";
    llmModal.classList.remove("hidden");
  };
  document.getElementById("btnCloseLlmModal").onclick = () =>
    llmModal.classList.add("hidden");
  document.getElementById("btnCancelLlm").onclick = () =>
    llmModal.classList.add("hidden");
  document.getElementById("btnSaveLlm").onclick = async () => {
    const res = await apiPost("/api/settings/llm", {
      enabled: document.getElementById("llmEnabledCheck").checked ? "1" : "",
      base_url: document.getElementById("llmBaseUrlInput").value,
      model: document.getElementById("llmModelInput").value,
      api_key: document.getElementById("llmApiKeyInput").value,
    });
    llmModal.classList.add("hidden");
    if (res.state) renderAll(res.state);
  };
});
