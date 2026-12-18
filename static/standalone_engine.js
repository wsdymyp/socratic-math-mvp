// 「数智伴学」纯本地离线核心引擎（支持 Android APK / PWA 100% 无服务器独立运行）
// 包含：有理数精确多项式符号验算器 + 苏格拉底 ABCD 选择题树 + BKT 知识追踪 + 限时闭卷测评 + localStorage 持久化

(function (global) {
  "use strict";

  const STORAGE_KEY = "shuzhi_socratic_math_android_v1";

  function nowTimeStr() {
    const d = new Date();
    return [d.getHours(), d.getMinutes(), d.getSeconds()]
      .map((n) => String(n).padStart(2, "0"))
      .join(":");
  }

  function nowDateTimeStr() {
    const d = new Date();
    const ymd = [
      d.getFullYear(),
      String(d.getMonth() + 1).padStart(2, "0"),
      String(d.getDate()).padStart(2, "0"),
    ].join("-");
    const hm = [d.getHours(), d.getMinutes()]
      .map((n) => String(n).padStart(2, "0"))
      .join(":");
    return `${ymd} ${hm}`;
  }

  // ==================== 1. 精确有理数与一元线性代数符号验算器 ====================
  function gcd(a, b) {
    a = Math.abs(a);
    b = Math.abs(b);
    while (b !== 0) {
      const t = b;
      b = a % b;
      a = t;
    }
    return a || 1;
  }

  class Frac {
    constructor(n, d = 1) {
      if (d === 0) throw new Error("除数不能为 0");
      if (d < 0) {
        n = -n;
        d = -d;
      }
      const g = gcd(n, d);
      this.n = n / g;
      this.d = d / g;
    }
    add(o) {
      return new Frac(this.n * o.d + o.n * this.d, this.d * o.d);
    }
    sub(o) {
      return new Frac(this.n * o.d - o.n * this.d, this.d * o.d);
    }
    mul(o) {
      return new Frac(this.n * o.n, this.d * o.d);
    }
    div(o) {
      if (o.n === 0) throw new Error("除数不能为 0");
      return new Frac(this.n * o.d, this.d * o.n);
    }
    neg() {
      return new Frac(-this.n, this.d);
    }
    eq(o) {
      return this.n === o.n && this.d === o.d;
    }
    toString() {
      return this.d === 1 ? String(this.n) : `${this.n}/${this.d}`;
    }
    toTex() {
      if (this.d === 1) return String(this.n);
      return this.n < 0
        ? `-\\frac{${Math.abs(this.n)}}{${this.d}}`
        : `\\frac{${this.n}}{${this.d}}`;
    }
  }

  // 线性多项式 a*x + b
  class LinPoly {
    constructor(a = new Frac(0), b = new Frac(0)) {
      this.a = a; // x 系数
      this.b = b; // 常数项
    }
    add(o) {
      return new LinPoly(this.a.add(o.a), this.b.add(o.b));
    }
    sub(o) {
      return new LinPoly(this.a.sub(o.a), this.b.sub(o.b));
    }
    neg() {
      return new LinPoly(this.a.neg(), this.b.neg());
    }
    mul(o) {
      if (this.a.n !== 0 && o.a.n !== 0) {
        throw new Error("当前草稿逐行验算聚焦一元一次代数变形");
      }
      if (this.a.n === 0) {
        return new LinPoly(o.a.mul(this.b), o.b.mul(this.b));
      }
      return new LinPoly(this.a.mul(o.b), this.b.mul(o.b));
    }
    div(o) {
      if (o.a.n !== 0 || o.b.n === 0) throw new Error("分母需为非零常数");
      return new LinPoly(this.a.div(o.b), this.b.div(o.b));
    }
  }

  function plainToTex(expr) {
    let s = String(expr || "").trim();
    s = s.replace(/\(([^()]+)\)\s*\/\s*\(([^()]+)\)/g, "\\frac{$1}{$2}");
    s = s.replace(/\(([^()]+)\)\s*\/\s*([a-zA-Z0-9]+)/g, "\\frac{$1}{$2}");
    s = s.replace(/([a-zA-Z0-9]+)\s*\/\s*\(([^()]+)\)/g, "\\frac{$1}{$2}");
    s = s.replace(/\b(\d+[a-zA-Z]?)\s*\/\s*(\d+)\b/g, "\\frac{$1}{$2}");
    s = s.replace(/\^\(([^()]+)\)/g, "^{$1}");
    s = s.replace(/\^([0-9a-zA-Z+-]+)/g, "^{$1}");
    s = s.replace(/\*/g, "");
    return s;
  }

  function normalizeAlgebraExpr(raw) {
    let s = String(raw || "").trim().replace(/^\$+|\$+$/g, "");
    while (s.includes("\\frac")) {
      const next = s.replace(/\\frac\{([^{}]+)\}\{([^{}]+)\}/g, "(($1)/($2))");
      if (next === s) break;
      s = next;
    }
    s = s
      .replace(/（/g, "(")
      .replace(/）/g, ")")
      .replace(/＝/g, "=")
      .replace(/＋/g, "+")
      .replace(/－|—|–/g, "-")
      .replace(/×|·|\\times|\\cdot/g, "*")
      .replace(/÷|\\div/g, "/")
      .replace(/[Xｘ]/g, "x")
      .replace(/\s+/g, "");
    s = s.replace(/^(解[:：]?|第?\d+[步.、:：)]|[①②③④⑤⑥])/, "");
    s = s.replace(/(\d)(x)/g, "$1*$2");
    s = s.replace(/(\d)\(/g, "$1*(");
    s = s.replace(/\)(x|\d|\()/g, ")*$1");
    s = s.replace(/(x)\(/g, "$1*(");
    return s;
  }

  function parseLinearExpr(exprStr) {
    const tokens = [];
    let i = 0;
    while (i < exprStr.length) {
      const ch = exprStr[i];
      if ("+-*/()".includes(ch)) {
        tokens.push(ch);
        i++;
      } else if (ch === "x") {
        tokens.push("x");
        i++;
      } else if (/\d/.test(ch)) {
        let num = "";
        while (i < exprStr.length && /\d/.test(exprStr[i])) {
          num += exprStr[i++];
        }
        tokens.push(Number(num));
      } else {
        throw new Error(`无法识别符号 '${ch}'`);
      }
    }

    let pos = 0;
    function parseAddSub() {
      let left = parseMulDiv();
      while (pos < tokens.length && (tokens[pos] === "+" || tokens[pos] === "-")) {
        const op = tokens[pos++];
        const right = parseMulDiv();
        left = op === "+" ? left.add(right) : left.sub(right);
      }
      return left;
    }
    function parseMulDiv() {
      let left = parseUnary();
      while (pos < tokens.length && (tokens[pos] === "*" || tokens[pos] === "/")) {
        const op = tokens[pos++];
        const right = parseUnary();
        left = op === "*" ? left.mul(right) : left.div(right);
      }
      return left;
    }
    function parseUnary() {
      if (tokens[pos] === "+") {
        pos++;
        return parseUnary();
      }
      if (tokens[pos] === "-") {
        pos++;
        return parseUnary().neg();
      }
      return parsePrimary();
    }
    function parsePrimary() {
      const tk = tokens[pos];
      if (tk === "(") {
        pos++;
        const inner = parseAddSub();
        if (tokens[pos] !== ")") throw new Error("括号未闭合");
        pos++;
        return inner;
      }
      if (tk === "x") {
        pos++;
        return new LinPoly(new Frac(1), new Frac(0));
      }
      if (typeof tk === "number") {
        pos++;
        return new LinPoly(new Frac(0), new Frac(tk));
      }
      throw new Error("表达式语法不完整");
    }

    const res = parseAddSub();
    if (pos !== tokens.length) throw new Error("多余符号");
    return res;
  }

  function parseEquationJS(rawEq) {
    const norm = normalizeAlgebraExpr(rawEq);
    const parts = norm.split("=");
    if (parts.length !== 2 || !parts[0] || !parts[1]) {
      throw new Error("缺少等号 '='");
    }
    const lhs = parseLinearExpr(parts[0]);
    const rhs = parseLinearExpr(parts[1]);
    const diff = lhs.sub(rhs);
    const root = diff.a.n !== 0 ? diff.b.neg().div(diff.a) : null;
    const isSolved =
      (parts[0] === "x" && rhs.a.n === 0) || (parts[1] === "x" && lhs.a.n === 0);
    return {
      raw: rawEq.trim(),
      tex: plainToTex(rawEq.trim()),
      lhs,
      rhs,
      diff,
      root,
      isSolved,
    };
  }

  function areEqEquivalent(e1, e2) {
    if (e1.diff.a.n === 0 || e2.diff.a.n === 0) return false;
    const ratio = e2.diff.a.div(e1.diff.a);
    return ratio.n !== 0 && e2.diff.b.eq(e1.diff.b.mul(ratio));
  }

  function verifyDraftLinesJS(refEqStr, linesArr) {
    const ref = parseEquationJS(refEqStr);
    const stepReports = [];
    let prev = ref;

    for (let idx = 0; idx < linesArr.length; idx++) {
      const line = linesArr[idx];
      const lineNo = idx + 1;
      let curr;
      try {
        curr = parseEquationJS(line);
      } catch (err) {
        return {
          ok: false,
          status: "syntax_error",
          error_line: lineNo,
          dimension: "步骤书写不规范",
          step_reports: stepReports,
          message: `第 ${lineNo} 行 \`${line}\` 不是完整等式（${err.message}）。`,
        };
      }

      if (areEqEquivalent(prev, curr)) {
        stepReports.push({ line: lineNo, raw: line, tex: curr.tex, valid: true });
        prev = curr;
      } else {
        // 错因分类
        let errType = "合并同类项或算术计算失误";
        let dim = "运算与符号粗心";
        let msg = `📸 **手写草稿识图排雷**：识别到**第 ${lineNo} 行** $${curr.tex}$ 与上一步不等价，请复查系数与加减！`;

        const prevHasFrac =
          prev.lhs.a.d !== 1 || prev.lhs.b.d !== 1 || prev.rhs.a.d !== 1 || prev.rhs.b.d !== 1;
        const currAllInt =
          curr.lhs.a.d === 1 && curr.lhs.b.d === 1 && curr.rhs.a.d === 1 && curr.rhs.b.d === 1;

        const deltaX = curr.diff.a.sub(prev.diff.a);
        const deltaC = curr.diff.b.sub(prev.diff.b);

        if (prevHasFrac && currAllInt) {
          errType = "去分母漏乘不含分母的独立常数项";
          dim = "步骤书写不规范";
          msg = `📸 **手写草稿识图排雷**：识别到你手写草稿的**第 ${lineNo} 行**为 $${curr.tex}$。去分母时每一项都要乘公倍数，看看那个**没有分母的常数项**是不是漏乘了？`;
        } else if (
          deltaX.n !== 0 &&
          deltaC.n === 0 &&
          (deltaX.eq(prev.rhs.a.mul(new Frac(2))) || deltaX.eq(prev.lhs.a.mul(new Frac(-2))))
        ) {
          errType = "移项忘变号（未知数项）";
          dim = "运算与符号粗心";
          msg = `📸 **手写草稿识图排雷**：识别到**第 ${lineNo} 行** $${curr.tex}$ 中，含 $x$ 的项跨过等号移项时**忘记变号**啦！`;
        } else if (prev.raw.includes("(") && !curr.raw.includes("(")) {
          errType = "去括号漏乘或符号未变";
          dim = "概念公式遗忘";
          msg = `📸 **手写草稿识图排雷**：识别到**第 ${lineNo} 行** $${curr.tex}$ 去括号有误，请检查括号外系数是否乘到了每一项！`;
        }

        stepReports.push({
          line: lineNo,
          raw: line,
          tex: curr.tex,
          valid: false,
          error_type: errType,
        });
        return {
          ok: false,
          status: "step_error",
          error_line: lineNo,
          error_type: errType,
          dimension: dim,
          step_reports: stepReports,
          message: msg,
        };
      }
    }

    return {
      ok: true,
      status: "solved_cleanly",
      step_reports: stepReports,
      message: `✅ **手写草稿识图验算全对**：共识别 ${linesArr.length} 步手写推导（末行 $${prev.tex}$），每一步均严谨等价！`,
    };
  }

  // ==================== 2. BKT 贝叶斯知识追踪 ====================
  function updateBktMastery(prior, isCorrect, wrongClicks = 0, isVariant = false, isExam = false) {
    const P_T = 0.16,
      P_S = 0.1,
      P_G = 0.25;
    prior = Math.max(0.05, Math.min(0.98, prior));
    if (isCorrect) {
      let w = 0.12;
      if (isExam || isVariant) w = 1.0;
      else if (wrongClicks === 0) w = 0.92;
      else if (wrongClicks === 1) w = 0.6;
      else if (wrongClicks === 2) w = 0.35;
      const pFull = (prior * (1 - P_S)) / (prior * (1 - P_S) + (1 - prior) * P_G);
      const post = prior + w * (pFull - prior);
      const next = post + (1 - post) * (P_T * w);
      return Math.round(Math.max(0.08, Math.min(0.99, next)) * 100) / 100;
    } else {
      const post = (prior * P_S) / (prior * P_S + (1 - prior) * (1 - P_G));
      const next = isVariant || isExam ? Math.max(0.14, post * 0.85) : Math.max(0.12, post + 0.02);
      return Math.round(Math.max(0.08, Math.min(0.99, next)) * 100) / 100;
    }
  }

  // ==================== 3. 内置教材知识图谱与全套 ABCD 苏格拉底题库 ====================
  const SEED_KNOWLEDGE_GRAPH = [
    { kp_id: "arith_assumption", name: "算术假设法与抬腿模型", grade: "小学五年级", prereq_id: null, mastery: 0.78, attempts: 5 },
    { kp_id: "alg_int_ops", name: "整式加减与去括号变号法则", grade: "初中七年级", prereq_id: null, mastery: 0.84, attempts: 9 },
    { kp_id: "alg_linear_eq_denom", name: "一元一次方程·去分母与移项", grade: "初中七年级", prereq_id: "alg_int_ops", mastery: 0.52, attempts: 6 },
    { kp_id: "alg_word_modeling", name: "一元一次方程实际应用建模", grade: "初中七年级", prereq_id: "alg_linear_eq_denom", mastery: 0.68, attempts: 4 },
    { kp_id: "alg_param_linear", name: "含参方程与分式隐含限制条件", grade: "初中七年级", prereq_id: "alg_linear_eq_denom", mastery: 0.36, attempts: 3 },
    { kp_id: "geo_triangle_ineq", name: "三角形三边关系与勾股定理", grade: "初中八年级", prereq_id: null, mastery: 0.81, attempts: 7 },
    { kp_id: "geo_median_auxiliary", name: "全等三角形·倍长中线与折叠模型", grade: "初中八年级", prereq_id: "geo_triangle_ineq", mastery: 0.41, attempts: 4 },
  ];

  const BUILTIN_PROBLEMS = {
    p1: {
      id: "p1",
      title: "高频易错：含分母一元一次方程求解",
      grade_tag: "初中七年级 · 人教版第三章",
      kp_id: "alg_linear_eq_denom",
      type: "equation",
      symbolic_eq: "(2*x - 1)/3 - 1 = (x + 2)/2",
      stem: "解方程：$$\\frac{2x - 1}{3} - 1 = \\frac{x + 2}{2}$$",
      answer: "14",
      correct_option: "C",
      final_options: [
        { key: "A", tex: "$x = 10$" },
        { key: "B", tex: "$x = 9$" },
        { key: "C", tex: "$x = 14$" },
        { key: "D", tex: "$x = -2$" },
      ],
      explanation_tex: "两边同乘 $6$（三项都要乘）得 $2(2x-1) - 6 = 3(x+2)$，去括号得 $4x - 8 = 3x + 6$，移项得 $x = 14$。",
      handwriting_samples: [
        { id: "hw_p1_err1", label: "📸 样张1：去分母漏乘 -1", ink_lines: ["2(2x - 1) - 1 = 3(x + 2)", "4x - 2 - 1 = 3x + 6", "x = 9"] },
        { id: "hw_p1_err2", label: "📸 样张2：移项忘变号", ink_lines: ["2(2x - 1) - 6 = 3(x + 2)", "4x - 8 = 3x + 6", "4x + 3x = 6 + 8"] },
        { id: "hw_p1_ok", label: "📸 样张3：标准满分步骤", ink_lines: ["2(2x - 1) - 6 = 3(x + 2)", "4x - 8 = 3x + 6", "x = 14"] },
      ],
      mcq_steps: [
        {
          level: 1,
          stage: "L1 审题锚定",
          prompt_tex: "观察方程 $\\frac{2x - 1}{3} - 1 = \\frac{x + 2}{2}$，为了一次性去掉分母 $3$ 和 $2$，下列去分母方案正确的是？",
          options: [
            { key: "A", tex: "两边同乘 $6$，只有左右两个分数（共 $2$ 项）需要乘 $6$", is_correct: false, error_dim: "步骤书写不规范", feedback_tex: "❌ 掉进头号易错陷阱啦！中间孤零零的常数 $-1$ 也是左边的一项，不乘 $6$ 天平就歪啦！" },
            { key: "B", tex: "两边同乘 $6$，包括独立常数 $-1$ 在内总共 $3$ 项都要乘 $6$", is_correct: true, feedback_tex: "✅ 审题严密！左右共 $3$ 项，每一项都必须乘最小公倍数 $6$。" },
            { key: "C", tex: "两边同乘 $5$（$3 + 2 = 5$），总共 $3$ 项都要乘", is_correct: false, error_dim: "概念公式遗忘", feedback_tex: "❌ 最小公倍数不是分母相加哦！能同时被 $3$ 和 $2$ 整除的最小正整数是 $6$。" },
            { key: "D", tex: "直接把分母划掉，写成 $(2x - 1) - 1 = x + 2$", is_correct: false, error_dim: "概念公式遗忘", feedback_tex: "❌ 分数线代表除法，不能直接擦掉分母！" },
          ],
        },
        {
          level: 2,
          stage: "L2 去分母加括号",
          prompt_tex: "把方程每一项都乘以 $6$ 并约分后，哪一步写法**完全规范**？",
          options: [
            { key: "A", tex: "$2(2x - 1) - 1 = 3(x + 2)$", is_correct: false, error_dim: "步骤书写不规范", feedback_tex: "❌ 中间的 $-1$ 还是没乘 $6$ 哦！$-1 \\times 6 = -6$。" },
            { key: "B", tex: "$4x - 1 - 6 = 3x + 2$", is_correct: false, error_dim: "概念公式遗忘", feedback_tex: "❌ 分数线自带“隐形括号”，分子是多项式整体，约分后必须先套上括号！" },
            { key: "C", tex: "$2(2x - 1) - 6 = 3(x + 2)$", is_correct: true, feedback_tex: "✅ 既给分子套上了括号，也没漏乘 $-6$！" },
            { key: "D", tex: "$3(2x - 1) - 6 = 2(x + 2)$", is_correct: false, error_dim: "运算与符号粗心", feedback_tex: "❌ 约分乘反啦：$6 \\div 3 = 2$，左边括号外应为 $2$！" },
          ],
        },
        {
          level: 3,
          stage: "L3 去括号合并",
          prompt_tex: "将 $2(2x - 1) - 6 = 3(x + 2)$ 展开括号并合并左边常数项，结果应为？",
          options: [
            { key: "A", tex: "$4x - 8 = 3x + 6$", is_correct: true, feedback_tex: "✅ 精准！$4x - 2 - 6 = 4x - 8$，右边 $3x + 6$！" },
            { key: "B", tex: "$4x + 2 - 6 = 3x + 6$", is_correct: false, error_dim: "运算与符号粗心", feedback_tex: "❌ 括号里是减号：$2 \\times (-1) = -2$，不是 $+2$！" },
            { key: "C", tex: "$4x - 2 - 6 = 3x + 2$", is_correct: false, error_dim: "概念公式遗忘", feedback_tex: "❌ 右边 $3(x + 2)$ 展开时 $3$ 也要乘 $+2$ 得 $+6$！" },
            { key: "D", tex: "$2x - 8 = 3x + 6$", is_correct: false, error_dim: "运算与符号粗心", feedback_tex: "❌ 左边 $2 \\times 2x = 4x$！" },
          ],
        },
        {
          level: 4,
          stage: "L4 移项变号求解",
          prompt_tex: "最后一步：对 $4x - 8 = 3x + 6$ 移项求解，正确得数是？",
          options: [
            { key: "A", tex: "$4x + 3x = 6 + 8 \\Rightarrow x = 2$", is_correct: false, error_dim: "运算与符号粗心", feedback_tex: "❌ 右边的 $+3x$ 移到左边必须变号为 $-3x$！" },
            { key: "B", tex: "$4x - 3x = 6 - 8 \\Rightarrow x = -2$", is_correct: false, error_dim: "运算与符号粗心", feedback_tex: "❌ 左边的 $-8$ 移到右边必须变号为 $+8$！" },
            { key: "C", tex: "$4x - 3x = 6 + 8 \\Rightarrow x = 14$", is_correct: true, feedback_tex: "🎉 母题完美通关！请完成下方同构变式题验真！" },
            { key: "D", tex: "$4x - 3x = 6 + 8 \\Rightarrow x = 12$", is_correct: false, error_dim: "运算与符号粗心", feedback_tex: "❌ $6 + 8$ 口算失误啦，再算一下！" },
          ],
        },
      ],
      variant: {
        stem: "【当场变式验真】方程 $\\frac{x + 1}{2} - 1 = \\frac{x - 1}{4}$ 的解是？",
        options: [
          { key: "A", tex: "$x = 1$" },
          { key: "B", tex: "$x = -1$" },
          { key: "C", tex: "$x = 3$（漏乘 $-1$ 易错解）" },
          { key: "D", tex: "$x = 5$" },
        ],
        correct_option: "A",
        explanation: "两边同乘 $4$ 得 $2(x + 1) - 4 = x - 1 \\Rightarrow 2x - 2 = x - 1 \\Rightarrow x = 1$（选 **A**）。",
      },
    },
    p2: {
      id: "p2",
      title: "防超纲实测：经典鸡兔同笼（小学算术 vs 初中方程自动切换）",
      grade_tag: "小学五年级 / 初中七年级",
      kp_id: "arith_assumption",
      type: "word_problem",
      symbolic_eq: "4*x + 2*(35 - x) = 94",
      stem: "笼子里有若干只鸡和兔。从上面数，有 $35$ 个头；从下面数，有 $94$ 只脚。请问其中**兔**有多少只？",
      answer: "12",
      correct_option: "B",
      final_options: [
        { key: "A", tex: "$10$ 只" },
        { key: "B", tex: "$12$ 只" },
        { key: "C", tex: "$23$ 只（鸡的只数）" },
        { key: "D", tex: "$14$ 只" },
      ],
      explanation_tex: "假设 $35$ 只全是鸡共 $70$ 只脚，少算 $94 - 70 = 24$ 只脚，每只兔少算 $2$ 只脚，故兔有 $24 \\div 2 = 12$ 只（选 **B**）。",
      handwriting_samples: [
        { id: "hw_p2_eq", label: "📸 样张：列方程草稿（测小学超纲拦截）", ink_lines: ["4x + 2(35 - x) = 94", "2x = 24", "x = 12"] },
      ],
      mcq_steps_elementary: [
        {
          level: 1,
          stage: "L1 方法选择（小学防超纲护栏）",
          prompt_tex: "鸡和兔共 $35$ 个头、$94$ 只脚。在**小学算术阶段**，第一步应如何破题？",
          options: [
            { key: "A", tex: "【假设法】：先假设 $35$ 只全都是鸡，算出应有几只脚", is_correct: true, feedback_tex: "✅ 完全符合小学新课标算术思维！" },
            { key: "B", tex: "直接用 $94 \\div 35$", is_correct: false, error_dim: "模型迁移卡壳", feedback_tex: "❌ 鸡兔脚数不同，不能直接平均除哦！" },
            { key: "C", tex: "直接用 $94 \\div 4$ 求兔子", is_correct: false, error_dim: "审题漏看隐含条件", feedback_tex: "❌ $94$ 只脚里还混着鸡的脚呢！" },
            { key: "D", tex: "设兔 $x$ 只、鸡 $y$ 只，列二元一次方程组", is_correct: false, is_out_of_syllabus: true, error_dim: "模型迁移卡壳", feedback_tex: "🚧 **防超纲护栏拦截**：二元一次方程组是初中内容！当前锁定为【小学算术护栏】，请选假设法！" },
          ],
        },
        {
          level: 2,
          stage: "L2 计算脚数差额",
          prompt_tex: "假设 $35$ 只全是鸡（每只 $2$ 脚），比实际的 $94$ 只脚**少了多少只**？",
          options: [
            { key: "A", tex: "$35 \\times 2 = 70$（只），比实际少 $94 - 70 = 24$（只）", is_correct: true, feedback_tex: "✅ 算得真准！总共少算了 $24$ 只脚。" },
            { key: "B", tex: "$35 \\times 4 = 140$（只）", is_correct: false, error_dim: "审题漏看隐含条件", feedback_tex: "❌ 每只鸡是 $2$ 只脚不是 $4$ 只脚哦！" },
            { key: "C", tex: "$35 \\times 2 = 70$，少算了 $14$ 只脚", is_correct: false, error_dim: "运算与符号粗心", feedback_tex: "❌ 再心算一遍 $94 - 70$ 是多少？" },
            { key: "D", tex: "$94 - 35 = 59$（只）", is_correct: false, error_dim: "概念公式遗忘", feedback_tex: "❌ 脚数不能直接减头数，要先算 $35 \\times 2$！" },
          ],
        },
        {
          level: 3,
          stage: "L3 脚数差归因求兔",
          prompt_tex: "每把 $1$ 只兔当成鸡少算 $4 - 2 = 2$ 只脚，共少算 $24$ 只脚，那么**兔**有几只？",
          options: [
            { key: "A", tex: "$24 \\div (4 + 2) = 4$（只）", is_correct: false, error_dim: "概念公式遗忘", feedback_tex: "❌ 单只脚数差是 $4 - 2 = 2$，不是 $4 + 2$！" },
            { key: "B", tex: "$24 \\div (4 - 2) = 12$（只）兔", is_correct: true, feedback_tex: "🎉 算术假设法完美通关：兔有 $12$ 只！" },
            { key: "C", tex: "$35 - 12 = 23$（只）兔", is_correct: false, error_dim: "审题漏看隐含条件", feedback_tex: "❌ 假设全是鸡时，$24 \\div 2 = 12$ 直接求出的就是兔，$23$ 是鸡！" },
            { key: "D", tex: "$24 \\div 4 = 6$（只）", is_correct: false, error_dim: "模型迁移卡壳", feedback_tex: "❌ 每只兔少算的是 $2$ 只脚，应除以 $2$！" },
          ],
        },
      ],
      mcq_steps_middle: [
        {
          level: 1,
          stage: "L1 代数设元建模（初中方程护栏）",
          prompt_tex: "设兔有 $x$ 只，共 $35$ 个头、$94$ 只脚，一元一次方程应列为？",
          options: [
            { key: "A", tex: "鸡 $(35 - x)$ 只，方程 $4x + 2(35 - x) = 94$", is_correct: true, feedback_tex: "✅ 代数建模一步到位！" },
            { key: "B", tex: "方程 $2x + 4(35 - x) = 94$", is_correct: false, error_dim: "审题漏看隐含条件", feedback_tex: "❌ 兔有 $4$ 只脚，设兔为 $x$ 应是 $4x$！" },
            { key: "C", tex: "方程 $4x + 2(x - 35) = 94$", is_correct: false, error_dim: "概念公式遗忘", feedback_tex: "❌ 鸡是 $(35 - x)$ 只，不是 $(x - 35)$！" },
            { key: "D", tex: "$4x + 2x = 94$", is_correct: false, error_dim: "审题漏看隐含条件", feedback_tex: "❌ 鸡兔数量不一定相等哦！" },
          ],
        },
        {
          level: 2,
          stage: "L2 去括号求解",
          prompt_tex: "化简 $4x + 2(35 - x) = 94$ 解得 $x$ 为？",
          options: [
            { key: "A", tex: "$4x + 70 - x = 94 \\Rightarrow x = 8$", is_correct: false, error_dim: "概念公式遗忘", feedback_tex: "❌ $2(35 - x)$ 展开应为 $70 - 2x$！" },
            { key: "B", tex: "$4x + 70 - 2x = 94 \\Rightarrow 2x = 24 \\Rightarrow x = 12$", is_correct: true, feedback_tex: "🎉 完美解出 $x = 12$！" },
            { key: "C", tex: "$6x = 24 \\Rightarrow x = 4$", is_correct: false, error_dim: "运算与符号粗心", feedback_tex: "❌ 注意括号内是 $-x$！" },
            { key: "D", tex: "$2x = 164 \\Rightarrow x = 82$", is_correct: false, error_dim: "运算与符号粗心", feedback_tex: "❌ $+70$ 移项到右边应变为 $-70$！" },
          ],
        },
      ],
      variant: {
        stem: "【当场变式验真】自行车（$2$ 轮）和三轮车（$3$ 轮）共 $10$ 辆，共 $26$ 个轮子，**三轮车**有几辆？",
        options: [
          { key: "A", tex: "$4$ 辆" },
          { key: "B", tex: "$5$ 辆" },
          { key: "C", tex: "$6$ 辆" },
          { key: "D", tex: "$8$ 辆" },
        ],
        correct_option: "C",
        explanation: "假设全是自行车共 $20$ 轮，少算 $6$ 轮，故三轮车有 $6 \\div (3-2) = 6$ 辆（选 **C**）。",
      },
    },
    p3: {
      id: "p3",
      title: "几何辅助线破题：三角形中线取值范围（倍长中线）",
      grade_tag: "初中八年级 · 全等三角形",
      kp_id: "geo_median_auxiliary",
      type: "geometry",
      symbolic_eq: null,
      stem: "在 $\\triangle ABC$ 中，已知 $AB = 8$，$AC = 6$，$AD$ 是 $BC$ 边上的中线。求中线 $AD$ 长度的取值范围。",
      answer: "1<AD<7",
      correct_option: "B",
      final_options: [
        { key: "A", tex: "$2 < AD < 14$（忘除以 $2$）" },
        { key: "B", tex: "$1 < AD < 7$" },
        { key: "C", tex: "$1 \\le AD \\le 7$" },
        { key: "D", tex: "$2 < AD < 7$" },
      ],
      explanation_tex: "倍长 $AD$ 至 $E$ 使 $DE=AD$，证 $\\triangle ADC \\cong \\triangle EDB\\ (\\text{SAS})$ 得 $BE=AC=6$。在 $\\triangle ABE$ 中 $8-6 < 2AD < 8+6 \\Rightarrow 1 < AD < 7$（选 **B**）。",
      handwriting_samples: [],
      mcq_steps: [
        {
          level: 1,
          stage: "L1 识模型添辅助线",
          prompt_tex: "已知 $AB=8, AC=6$，$AD$ 是**中线**（$BD=CD$）。应添哪条辅助线把分散的边集中到一个三角形？",
          options: [
            { key: "A", tex: "作高线 $AE \\perp BC$", is_correct: false, error_dim: "模型迁移卡壳", feedback_tex: "❌ 无角度条件，作高无法转移边长！紧盯“中点 $D$”想全等模型！" },
            { key: "B", tex: "【倍长中线】：延长 $AD$ 至 $E$ 使 $DE = AD$，连接 $BE$", is_correct: true, feedback_tex: "✅ 一眼命中！遇到中线求范围首选倍长中线构造全等！" },
            { key: "C", tex: "直接套 $8 - 6 < AD < 8 + 6$", is_correct: false, error_dim: "概念公式遗忘", feedback_tex: "❌ $AB, AC, AD$ 不围成同一个三角形，不能直接套三边关系！" },
            { key: "D", tex: "作 $\\angle BAC$ 的角平分线", is_correct: false, error_dim: "模型迁移卡壳", feedback_tex: "❌ 角平分线用不上中点条件哦！" },
          ],
        },
        {
          level: 2,
          stage: "L2 全等转移与范围还原",
          prompt_tex: "证得 $\\triangle ADC \\cong \\triangle EDB\\ (\\text{SAS})$ 后 $BE = AC = 6$，在 $\\triangle ABE$ 中三边为 $8, 6, 2AD$，则 **$AD$** 范围是？",
          options: [
            { key: "A", tex: "$2 < AD < 14$", is_correct: false, error_dim: "步骤书写不规范", feedback_tex: "❌ $2 < 2AD < 14$ 是 $2AD$ 的范围，别忘了两边同除以 $2$！" },
            { key: "B", tex: "$8 - 6 < 2AD < 8 + 6 \\Rightarrow 1 < AD < 7$", is_correct: true, feedback_tex: "🎉 满分几何推导！牢记除以 $2$ 得 $1 < AD < 7$！" },
            { key: "C", tex: "$1 \\le AD \\le 7$", is_correct: false, error_dim: "概念公式遗忘", feedback_tex: "❌ 三角形两边之和严格大于第三边，不能取等号！" },
            { key: "D", tex: "$2 < AD < 7$", is_correct: false, error_dim: "运算与符号粗心", feedback_tex: "❌ 左边 $2 \\div 2$ 也要除以 $2$ 变成 $1$ 哦！" },
          ],
        },
      ],
      variant: {
        stem: "【当场变式验真】在 $\\triangle ABC$ 中，$AB = 10, AC = 4$，$AD$ 为 $BC$ 中线，则 $AD$ 的**最大整数值**是？",
        options: [
          { key: "A", tex: "$13$" },
          { key: "B", tex: "$7$" },
          { key: "C", tex: "$6$" },
          { key: "D", tex: "$5$" },
        ],
        correct_option: "C",
        explanation: "$10 - 4 < 2AD < 10 + 4 \\Rightarrow 3 < AD < 7$，最大整数为 $6$（选 **C**）。",
      },
    },
    p4: {
      id: "p4",
      title: "审题隐含条件陷阱：含参一元一次方程定义",
      grade_tag: "初中七年级 · 期中高频压轴",
      kp_id: "alg_param_linear",
      type: "concept_trap",
      symbolic_eq: null,
      stem: "已知 $$(a - 2)x^{|a| - 1} + 8 = 0$$ 是关于 $x$ 的一元一次方程，求方程的解 $x$ 的值。",
      answer: "2",
      correct_option: "D",
      final_options: [
        { key: "A", tex: "$x = -2$（混淆了 $a$ 与 $x$）" },
        { key: "B", tex: "$x = \\pm 2$" },
        { key: "C", tex: "无解" },
        { key: "D", tex: "$x = 2$" },
      ],
      explanation_tex: "$|a| - 1 = 1$ 且 $a - 2 \\neq 0 \\Rightarrow a = -2$，代回得 $-4x + 8 = 0 \\Rightarrow x = 2$（选 **D**）。",
      handwriting_samples: [],
      mcq_steps: [
        {
          level: 1,
          stage: "L1 挖掘隐含限制",
          prompt_tex: "要使 $(a - 2)x^{|a| - 1} + 8 = 0$ 是关于 $x$ 的一元一次方程，参数 $a$ 必须满足？",
          options: [
            { key: "A", tex: "只需 $|a| - 1 = 1$", is_correct: false, error_dim: "审题漏看隐含条件", feedback_tex: "❌ 如果 $a - 2 = 0$，$x$ 项就消失啦！必须加上系数不为 $0$！" },
            { key: "B", tex: "同时满足 $|a| - 1 = 1$ 且一次项系数 $a - 2 \\neq 0$", is_correct: true, feedback_tex: "✅ 火眼金睛！牢记最高次项系数不为 $0$！" },
            { key: "C", tex: "$|a| - 1 = 0$", is_correct: false, error_dim: "概念公式遗忘", feedback_tex: "❌ 一次方程要求指数等于 $1$！" },
            { key: "D", tex: "$a - 2 = 1$", is_correct: false, error_dim: "概念公式遗忘", feedback_tex: "❌ 系数只要不等于 $0$ 即可，指数才必须等于 $1$！" },
          ],
        },
        {
          level: 2,
          stage: "L2 代回求方程的解",
          prompt_tex: "筛出 $a = -2$ 并代回原方程，求得 **$x$** 的值为？",
          options: [
            { key: "A", tex: "$a = -2$，所以选 $-2$", is_correct: false, error_dim: "审题漏看隐含条件", feedback_tex: "❌ 题目问的是解 $x$，不是参数 $a$！" },
            { key: "B", tex: "$-4x + 8 = 0 \\Rightarrow x = -2$", is_correct: false, error_dim: "运算与符号粗心", feedback_tex: "❌ $-4x = -8$ 两边除以 $-4$ 负负得正哦！" },
            { key: "C", tex: "取 $a = 2$ 无解", is_correct: false, error_dim: "审题漏看隐含条件", feedback_tex: "❌ $a = 2$ 已被排除！" },
            { key: "D", tex: "$-4x + 8 = 0 \\Rightarrow x = 2$", is_correct: true, feedback_tex: "🎉 完美避开所有陷阱解出 $x = 2$！" },
          ],
        },
      ],
      variant: {
        stem: "【当场变式验真】若 $(m - 3)x^{|m| - 2} - 6 = 0$ 是关于 $x$ 的一元一次方程，则 $x$ 为？",
        options: [
          { key: "A", tex: "$x = -3$" },
          { key: "B", tex: "$x = -1$" },
          { key: "C", tex: "$x = 1$" },
          { key: "D", tex: "$x = \\pm 1$" },
        ],
        correct_option: "B",
        explanation: "$m = -3 \\Rightarrow -6x - 6 = 0 \\Rightarrow x = -1$（选 **B**）。",
      },
    },
  };

  const PHOTO_SAMPLES = {
    photo_pythagoras: {
      title: "拍题识图：直角三角形折叠勾股求边长",
      type: "geometry",
      grade_tag: "八年级勾股定理 · 练习册实拍",
      kp_id: "geo_median_auxiliary",
      stem: "如图，在 $\\text{Rt}\\triangle ABC$ 中，$\\angle C = 90^\\circ$，$AC = 6$，$BC = 8$。将 $\\triangle ABC$ 沿 $AD$ 折叠使点 $C$ 落在斜边 $AB$ 上的点 $E$ 处，求 $CD$ 的长。",
      answer: "3",
      correct_option: "B",
      final_options: [
        { key: "A", tex: "$CD = 2$" },
        { key: "B", tex: "$CD = 3$" },
        { key: "C", tex: "$CD = 4$" },
        { key: "D", tex: "$CD = 5$" },
      ],
      explanation_tex: "$AB = 10, AE = AC = 6 \\Rightarrow BE = 4$。设 $CD = DE = x$，在 $\\text{Rt}\\triangle BDE$ 中 $x^2 + 4^2 = (8 - x)^2 \\Rightarrow x = 3$（选 **B**）。",
      mcq_steps: [
        {
          level: 1,
          stage: "L1 勾股求斜边与折叠转移",
          prompt_tex: "由两直角边 $AC=6, BC=8$ 及沿 $AD$ 折叠对称，可直接得出？",
          options: [
            { key: "A", tex: "斜边 $AB = 10$，折叠后 $AE = AC = 6$，剩余 $BE = 4$", is_correct: true, feedback_tex: "✅ 勾股数 $6,8,10$ 秒出斜边，折叠转移得 $BE=4$！" },
            { key: "B", tex: "斜边 $AB = 6 + 8 = 14$", is_correct: false, error_dim: "概念公式遗忘", feedback_tex: "❌ 斜边要用勾股定理 $\\sqrt{6^2+8^2}=10$！" },
            { key: "C", tex: "$E$ 是 $AB$ 中点，故 $BE = 5$", is_correct: false, error_dim: "审题漏看隐含条件", feedback_tex: "❌ $AE=6 \\neq 5$，点 $E$ 不是中点哦！" },
            { key: "D", tex: "$BE = BC = 8$", is_correct: false, error_dim: "模型迁移卡壳", feedback_tex: "❌ 折叠的是 $\\triangle ACD$，故 $AE=AC=6$！" },
          ],
        },
        {
          level: 2,
          stage: "L2 小直角三角形勾股方程",
          prompt_tex: "设 $CD = DE = x$，则 $BD = 8 - x$。在 $\\text{Rt}\\triangle BDE$ 中列方程求 $x$ 正确的是？",
          options: [
            { key: "A", tex: "$x^2 + (8 - x)^2 = 4^2$", is_correct: false, error_dim: "概念公式遗忘", feedback_tex: "❌ $\\angle DEB = 90^\\circ$ 对面的 $BD = 8-x$ 才是斜边！" },
            { key: "B", tex: "$x^2 + 4^2 = (8 - x)^2 \\Rightarrow x = 3$", is_correct: true, feedback_tex: "🎉 折叠勾股方程完美解出 $CD = 3$！" },
            { key: "C", tex: "$x^2 + 16 = 64 - x^2$", is_correct: false, error_dim: "概念公式遗忘", feedback_tex: "❌ $(8-x)^2 = 64 - 16x + x^2$，别漏了中间项 $-16x$！" },
            { key: "D", tex: "$x + 4 = 8 - x \\Rightarrow x = 2$", is_correct: false, error_dim: "概念公式遗忘", feedback_tex: "❌ 勾股定理是平方和相等！" },
          ],
        },
      ],
      variant: {
        stem: "【当场变式验真】$\\text{Rt}\\triangle ABC$ 中 $\\angle C=90^\\circ, AC=3, BC=4$，沿 $AD$ 折叠使 $C$ 落在 $AB$ 上的 $E$ 处，则 $CD$ 长为？",
        options: [
          { key: "A", tex: "$1$" },
          { key: "B", tex: "$\\frac{3}{2}$" },
          { key: "C", tex: "$2$" },
          { key: "D", tex: "$\\frac{5}{2}$" },
        ],
        correct_option: "B",
        explanation: "$AB=5, BE=2$，$x^2 + 2^2 = (4-x)^2 \\Rightarrow x = \\frac{3}{2}$（选 **B**）。",
      },
    },
    photo_frac_zero: {
      title: "拍题识图：分式值为零的分母隐含陷阱",
      type: "concept_trap",
      grade_tag: "八年级分式 · 错题本拍照",
      kp_id: "alg_param_linear",
      stem: "若分式 $$\\frac{|x| - 3}{x - 3}$$ 的值为 $0$，则 $x$ 的值为？",
      answer: "-3",
      correct_option: "A",
      final_options: [
        { key: "A", tex: "$x = -3$" },
        { key: "B", tex: "$x = 3$" },
        { key: "C", tex: "$x = \\pm 3$" },
        { key: "D", tex: "$x = 0$" },
      ],
      explanation_tex: "由 $|x|-3=0$ 且 $x-3 \\neq 0$ 得 $x = -3$（选 **A**）。",
      mcq_steps: [
        {
          level: 1,
          stage: "L1 分式值为零双重条件",
          prompt_tex: "分式 $\\frac{A}{B} = 0$ 必须满足的条件是？",
          options: [
            { key: "A", tex: "只需分子 $|x| - 3 = 0$", is_correct: false, error_dim: "审题漏看隐含条件", feedback_tex: "❌ 分母若同时为 $0$ 则分式无意义！" },
            { key: "B", tex: "分子 $|x| - 3 = 0$ 且分母 $x - 3 \\neq 0$", is_correct: true, feedback_tex: "✅ 双保险条件完全正确！" },
            { key: "C", tex: "分母 $x - 3 = 0$", is_correct: false, error_dim: "概念公式遗忘", feedback_tex: "❌ 分母永远不能为 $0$！" },
            { key: "D", tex: "分子等于分母", is_correct: false, error_dim: "概念公式遗忘", feedback_tex: "❌ 分子等于分母时值为 $1$！" },
          ],
        },
        {
          level: 2,
          stage: "L2 排除增根",
          prompt_tex: "过滤掉使分母为 $0$ 的值后，唯一解是？",
          options: [
            { key: "A", tex: "$x = -3$", is_correct: true, feedback_tex: "🎉 完美避坑解出 $x = -3$！" },
            { key: "B", tex: "$x = \\pm 3$", is_correct: false, error_dim: "审题漏看隐含条件", feedback_tex: "❌ $x=3$ 会让分母为 $0$，必须舍去！" },
            { key: "C", tex: "$x = 3$", is_correct: false, error_dim: "审题漏看隐含条件", feedback_tex: "❌ $x=3$ 时分母为 $0$ 无意义！" },
            { key: "D", tex: "无解", is_correct: false, error_dim: "运算与符号粗心", feedback_tex: "❌ $x=-3$ 完全合法哦！" },
          ],
        },
      ],
      variant: {
        stem: "【当场变式验真】若分式 $\\frac{x^2 - 4}{x + 2}$ 的值为 $0$，则 $x$ 为？",
        options: [
          { key: "A", tex: "$x = \\pm 2$" },
          { key: "B", tex: "$x = -2$" },
          { key: "C", tex: "$x = 2$" },
          { key: "D", tex: "$x = 4$" },
        ],
        correct_option: "C",
        explanation: "$x^2-4=0$ 且 $x+2 \\neq 0 \\Rightarrow x = 2$（选 **C**）。",
      },
    },
    photo_linear_eq: {
      title: "拍题识图：去括号与去分母综合方程",
      type: "equation",
      grade_tag: "七年级代数 · 作业本拍照",
      kp_id: "alg_linear_eq_denom",
      symbolic_eq: "(3*x + 1)/2 - 2 = (x - 1)/3",
      stem: "解方程：$$\\frac{3x + 1}{2} - 2 = \\frac{x - 1}{3}$$",
      answer: "1",
      correct_option: "A",
      final_options: [
        { key: "A", tex: "$x = 1$" },
        { key: "B", tex: "$x = -1$" },
        { key: "C", tex: "$x = \\frac{5}{7}$" },
        { key: "D", tex: "$x = 2$" },
      ],
      explanation_tex: "同乘 $6$ 得 $3(3x+1) - 12 = 2(x-1) \\Rightarrow 7x = 7 \\Rightarrow x = 1$（选 **A**）。",
      mcq_steps: [
        {
          level: 1,
          stage: "L1 去分母防漏乘",
          prompt_tex: "两边同乘 $6$ 去分母后正确的是？",
          options: [
            { key: "A", tex: "$3(3x + 1) - 2 = 2(x - 1)$", is_correct: false, error_dim: "步骤书写不规范", feedback_tex: "❌ 常数 $-2$ 漏乘 $6$ 啦！" },
            { key: "B", tex: "$3(3x + 1) - 12 = 2(x - 1)$", is_correct: true, feedback_tex: "✅ 三项全乘 $6$ 且套好括号！" },
            { key: "C", tex: "$9x + 1 - 12 = 2x - 1$", is_correct: false, error_dim: "概念公式遗忘", feedback_tex: "❌ 分子没加括号漏乘了常数！" },
            { key: "D", tex: "$2(3x + 1) - 12 = 3(x - 1)$", is_correct: false, error_dim: "运算与符号粗心", feedback_tex: "❌ 约分系数乘反了！" },
          ],
        },
        {
          level: 2,
          stage: "L2 展开移项求解",
          prompt_tex: "展开 $3(3x + 1) - 12 = 2(x - 1)$ 解得 $x$ 为？",
          options: [
            { key: "A", tex: "$9x - 9 = 2x - 2 \\Rightarrow 7x = 7 \\Rightarrow x = 1$", is_correct: true, feedback_tex: "🎉 一步不差解出 $x = 1$！" },
            { key: "B", tex: "$9x - 9 = 2x + 2$", is_correct: false, error_dim: "运算与符号粗心", feedback_tex: "❌ 右边 $2(x-1) = 2x - 2$！" },
            { key: "C", tex: "$11x = 7$", is_correct: false, error_dim: "运算与符号粗心", feedback_tex: "❌ $2x$ 移到左边要变 $-2x$！" },
            { key: "D", tex: "$7x = -11$", is_correct: false, error_dim: "运算与符号粗心", feedback_tex: "❌ $-9$ 移到右边变 $+9$！" },
          ],
        },
      ],
      variant: {
        stem: "【当场变式验真】方程 $\\frac{2x - 1}{2} - 1 = \\frac{x + 1}{4}$ 的解是？",
        options: [
          { key: "A", tex: "$x = 1$" },
          { key: "B", tex: "$x = \\frac{7}{3}$" },
          { key: "C", tex: "$x = 3$" },
          { key: "D", tex: "$x = \\frac{5}{3}$" },
        ],
        correct_option: "B",
        explanation: "同乘 $4$ 得 $2(2x-1) - 4 = x + 1 \\Rightarrow 3x = 7 \\Rightarrow x = \\frac{7}{3}$（选 **B**）。",
      },
    },
  };

  function makeDistractors(ansStr) {
    const clean = String(ansStr || "1").trim();
    const num = Number(clean);
    if (!Number.isNaN(num) && Number.isFinite(num)) {
      const cands = [num - 2, num, -num === num ? num + 3 : -num, num + 2];
      const keys = ["A", "B", "C", "D"];
      return {
        options: keys.map((k, i) => ({ key: k, tex: `$${cands[i]}$` })),
        correct_option: "B",
      };
    }
    const tex = plainToTex(clean);
    return {
      options: [
        { key: "A", tex: "条件不足 / 无解" },
        { key: "B", tex: `$${tex.replace(/</g, "\\le ")}$（边界误取等号）` },
        { key: "C", tex: `$${tex}$` },
        { key: "D", tex: "符号相反的变形结果" },
      ],
      correct_option: "C",
    };
  }

  // ==================== 4. 本地独立状态中心（LocalTutorEngine） ====================
  class LocalTutorEngine {
    constructor() {
      this._loadOrSeed();
    }

    _loadOrSeed() {
      try {
        const raw = localStorage.getItem(STORAGE_KEY);
        if (raw) {
          const saved = JSON.parse(raw);
          if (saved && saved.knowledge_graph && saved.parent_config) {
            Object.assign(this, saved);
            if (!this.active_session) this.selectProblem("p1", true);
            return;
          }
        }
      } catch (e) {}
      this.resetDemo(true);
    }

    _persist() {
      try {
        localStorage.setItem(
          STORAGE_KEY,
          JSON.stringify({
            llm_config: this.llm_config,
            parent_config: this.parent_config,
            knowledge_graph: this.knowledge_graph,
            error_matrix: this.error_matrix,
            ebbinghaus_queue: this.ebbinghaus_queue,
            metrics: this.metrics,
            custom_problems: this.custom_problems,
            exam_history: this.exam_history,
            active_exam: this.active_exam,
            active_session: this.active_session,
            telemetry_logs: this.telemetry_logs,
          })
        );
      } catch (e) {}
    }

    resetDemo(keepCustom = true) {
      this.llm_config = this.llm_config || {
        enabled: "",
        base_url: "https://generativelanguage.googleapis.com/v1beta/openai",
        api_key: "",
        model: "gemini-2.5-flash",
      };
      this.parent_config = {
        grade_guardrail: "小学五年级（人教版·算术思维护栏）",
        tutor_mode: "strict",
        anti_rush_seconds: 4,
        daily_limit_minutes: 45,
      };
      this.knowledge_graph = JSON.parse(JSON.stringify(SEED_KNOWLEDGE_GRAPH));
      this.error_matrix = {
        "概念公式遗忘": 2,
        "审题漏看隐含条件": 3,
        "模型迁移卡壳": 4,
        "运算与符号粗心": 5,
        "步骤书写不规范": 2,
      };
      this.ebbinghaus_queue = [
        {
          id: "eb_1",
          title: "含参一元一次方程最高次系数不为0限制",
          kp_name: "含参方程与分式隐含限制条件",
          reason: "L1 误选漏看系数限制项",
          schedule_tag: "第 1 天复练（今日必清）",
          status: "待核销",
          stem: "若 $(k - 4)x^{|k| - 3} + 12 = 0$ 是关于 $x$ 的一元一次方程，求 $x$ 的值。",
          answer: "3/2",
        },
        {
          id: "eb_2",
          title: "三角形中线倍长构造 SAS 全等求范围",
          kp_name: "全等三角形·倍长中线与折叠模型",
          reason: "模型迁移卡壳（不会添辅助线）",
          schedule_tag: "第 3 天复练（周末靶向卷）",
          status: "待核销",
          stem: "在 $\\triangle ABC$ 中，$AB = 9, AC = 5$，$AD$ 为 $BC$ 中线，求 $AD$ 范围。",
          answer: "2 < AD < 7",
        },
      ];
      this.metrics = {
        session_focus_minutes: 18,
        problems_attempted: 3,
        independent_solve_count: 2,
        blind_guess_intercept_count: 0,
        draft_stroke_total: 0,
        draft_ocr_count: 0,
        variant_verified_count: 1,
        pseudo_mastery_count: 0,
        exams_completed_count: (keepCustom && this.exam_history ? this.exam_history.length : 0),
      };
      if (!keepCustom || !this.custom_problems) this.custom_problems = {};
      if (!keepCustom || !this.exam_history) this.exam_history = [];
      this.active_exam = null;
      this.telemetry_logs = [];
      this.selectProblem("p1", true);
      this.logEvent(
        "离线引擎就绪",
        "info",
        "Android 本地独立教学与学情引擎已启动",
        "无需外部后端服务器，所有符号验算、ABCD 苏格拉底引导与学情数据均在本机独立运行。"
      );
      this._persist();
    }

    logEvent(category, severity, title, detail) {
      this.telemetry_logs.unshift({
        ts: nowTimeStr(),
        category,
        severity,
        title,
        detail,
      });
      this.telemetry_logs = this.telemetry_logs.slice(0, 40);
    }

    allProblems() {
      return Object.assign({}, BUILTIN_PROBLEMS, this.custom_problems || {});
    }

    getProblem(pid) {
      return (this.custom_problems && this.custom_problems[pid]) || BUILTIN_PROBLEMS[pid] || BUILTIN_PROBLEMS.p1;
    }

    getActiveMcqSteps(prob) {
      if (prob.id === "p2") {
        return this.parent_config.grade_guardrail.startsWith("小学")
          ? prob.mcq_steps_elementary
          : prob.mcq_steps_middle;
      }
      return prob.mcq_steps;
    }

    findKp(kpId) {
      return this.knowledge_graph.find((k) => k.kp_id === kpId) || null;
    }

    pushEbbinghaus(prob, reason, scheduleTag) {
      const kp = this.findKp(prob.kp_id);
      if (this.ebbinghaus_queue.some((e) => e.title === prob.title)) return;
      this.ebbinghaus_queue.unshift({
        id: `eb_${Date.now()}`,
        title: prob.title,
        kp_name: kp ? kp.name : prob.grade_tag,
        reason,
        schedule_tag: scheduleTag,
        status: "待核销",
        stem: prob.variant.stem.replace(/【.*?】/g, ""),
        answer: prob.variant.correct_option,
      });
    }

    selectProblem(pid, silent = false) {
      const prob = this.getProblem(pid);
      this.active_session = {
        problem_id: prob.id,
        step_idx: 0,
        step_started_at: Date.now() / 1000,
        last_wrong_click_at: 0,
        wrong_keys_current_step: [],
        last_feedback: null,
        completed_history: [],
        total_wrong_clicks: 0,
        draft_strokes: 0,
        last_draft_report: null,
        main_solved: false,
        variant_unlocked: false,
        variant_completed: false,
        variant_chosen_key: null,
        variant_passed: null,
        variant_feedback: null,
      };
      if (!silent) {
        this.logEvent("题目切换", "info", `进入题目：《${prob.title}》`, "已加载苏格拉底 ABCD 触控启发树。");
      }
      this._persist();
      return prob;
    }

    async handleApi(path, method = "GET", body = {}) {
      if (path === "/api/state") return this.exportState();

      if (path === "/api/problem/select") {
        this.selectProblem(body.problem_id || "p1");
        return { ok: true, state: this.exportState() };
      }

      if (path === "/api/tutor/choose_option") {
        const res = this._chooseOption(
          body.option_key,
          body.step_elapsed_sec,
          Number(body.draft_strokes || 0)
        );
        this._persist();
        return { ok: true, result: res, state: this.exportState() };
      }

      if (path === "/api/tutor/choose_variant") {
        const res = this._chooseVariant(body.option_key, Number(body.draft_strokes || 0));
        this._persist();
        return { ok: true, result: res, state: this.exportState() };
      }

      if (path === "/api/vision/recognize_draft") {
        const res = await this._recognizeDraft(body);
        this._persist();
        return { ok: true, result: res, state: this.exportState() };
      }

      if (path === "/api/vision/recognize_problem") {
        try {
          const prob = await this._recognizeProblem(body);
          this._persist();
          return { ok: true, result: { ok: true, problem: prob }, state: this.exportState() };
        } catch (err) {
          return { ok: false, error: err.message };
        }
      }

      if (path === "/api/problem/delete") {
        const pid = body.problem_id;
        if (this.custom_problems[pid]) {
          delete this.custom_problems[pid];
          if (this.active_session.problem_id === pid) this.selectProblem("p1", true);
          this._persist();
        }
        return { ok: true, state: this.exportState() };
      }

      if (path === "/api/exam/assign") {
        try {
          const ex = this._assignExam(body);
          this._persist();
          return { ok: true, exam: ex, state: this.exportState() };
        } catch (err) {
          return { ok: false, error: err.message };
        }
      }

      if (path === "/api/exam/submit") {
        const rep = this._submitExam(body.answers || {}, body.elapsed_sec);
        this._persist();
        return { ok: true, report: rep, state: this.exportState() };
      }

      if (path === "/api/exam/remediate") {
        this.active_exam = null;
        this.selectProblem(body.problem_id || "p1");
        this.logEvent("错题订正", "info", "从考后错题进入苏格拉底 ABCD 启发订正", "从 L1 审题重新分步引导。");
        this._persist();
        return { ok: true, state: this.exportState() };
      }

      if (path === "/api/exam/exit") {
        this.active_exam = null;
        this._persist();
        return { ok: true, state: this.exportState() };
      }

      if (path === "/api/parent/config") {
        ["grade_guardrail", "tutor_mode", "anti_rush_seconds", "daily_limit_minutes"].forEach((k) => {
          if (k in body) this.parent_config[k] = body[k];
        });
        if (this.active_session.problem_id === "p2" && "grade_guardrail" in body) {
          this.selectProblem("p2", true);
        }
        this.logEvent(
          "家长管控",
          "info",
          "已更新伴学管控规则",
          `护栏：${this.parent_config.grade_guardrail} ｜ 防盲猜冷却：${this.parent_config.anti_rush_seconds}s`
        );
        this._persist();
        return { ok: true, state: this.exportState() };
      }

      if (path === "/api/parent/verify_ebbinghaus") {
        const it = this.ebbinghaus_queue.find((e) => e.id === body.id);
        if (it) {
          it.status = "已拍照核销绿灯";
          this.logEvent("复练销账", "success", `已完成错题核销：《${it.title}》`, "靶向复练闭环完成！");
          this._persist();
        }
        return { ok: true, state: this.exportState() };
      }

      if (path === "/api/settings/llm") {
        ["enabled", "base_url", "api_key", "model"].forEach((k) => {
          if (k in body) this.llm_config[k] = String(body[k] || "").trim();
        });
        this._persist();
        return { ok: true, state: this.exportState() };
      }

      if (path === "/api/demo/reset") {
        this.resetDemo(true);
        return { ok: true, state: this.exportState() };
      }

      return { ok: false, error: "未知本地接口" };
    }

    _chooseOption(optionKey, clientElapsed, draftStrokes) {
      const sess = this.active_session;
      const prob = this.getProblem(sess.problem_id);
      const steps = this.getActiveMcqSteps(prob);

      if (draftStrokes > sess.draft_strokes) {
        this.metrics.draft_stroke_total += draftStrokes - sess.draft_strokes;
        sess.draft_strokes = draftStrokes;
      }
      if (sess.main_solved || sess.step_idx >= steps.length) return { ok: true };

      const now = Date.now() / 1000;
      const elapsed = clientElapsed != null ? Number(clientElapsed) : now - sess.step_started_at;
      const antiRush = Number(this.parent_config.anti_rush_seconds || 0);
      const rapidRetry = now - sess.last_wrong_click_at < 2.8 && sess.wrong_keys_current_step.length > 0;

      if ((antiRush > 0 && elapsed < antiRush && sess.wrong_keys_current_step.length === 0) || rapidRetry) {
        this.metrics.blind_guess_intercept_count += 1;
        const waitS = rapidRetry ? 3 : Math.max(1, Math.round(antiRush - elapsed));
        const msg = rapidRetry
          ? "⏳ **防连蒙乱点保护**：刚点错不到 $3$ 秒就急着猜下一个选项啦！请先读懂上方红色错因提示再选！"
          : `⏳ **防秒选盲猜保护**：新问题刚弹出不到 $${Math.floor(elapsed)}$ 秒就选啦！请先看清选项条件（还需审题 $${waitS}$ 秒）。`;
        sess.last_feedback = { type: "guard", key: optionKey, tex: msg };
        this.logEvent("行为风控", "warn", "拦截盲猜/秒选 ABCD 行为", "已冻结快速穷举点击，引导先审题或打草稿。");
        return { blocked: true, message: msg };
      }

      const curStep = steps[sess.step_idx];
      const chosen = curStep.options.find((o) => o.key === optionKey);
      if (!chosen) return { ok: false };

      if (chosen.is_correct) {
        sess.completed_history.push({
          level: curStep.level,
          stage: curStep.stage,
          chosen_key: chosen.key,
          chosen_tex: chosen.tex,
        });
        sess.step_idx += 1;
        sess.wrong_keys_current_step = [];
        sess.step_started_at = now;
        sess.last_wrong_click_at = 0;
        sess.last_feedback = { type: "correct", key: chosen.key, tex: chosen.feedback_tex };

        if (sess.step_idx >= steps.length) {
          sess.main_solved = true;
          sess.variant_unlocked = true;
          this.metrics.problems_attempted += 1;
          if (sess.total_wrong_clicks === 0) this.metrics.independent_solve_count += 1;

          const kp = this.findKp(prob.kp_id);
          const oldM = kp ? kp.mastery : 0.5;
          const newM = updateBktMastery(oldM, true, sess.total_wrong_clicks, false, false);
          if (kp) {
            kp.mastery = newM;
            kp.attempts += 1;
          }
          this.logEvent(
            "母题通关",
            "success",
            `通关《${prob.title}》（错选 ${sess.total_wrong_clicks} 次）`,
            `草稿动笔 ${sess.draft_strokes} 笔 ｜ 掌握度 ${Math.round(oldM * 100)}% → ${Math.round(newM * 100)}%。`
          );
        } else {
          this.logEvent("启发推进", "info", `通过 ${curStep.stage}（选 ${chosen.key}）`, "进入下一阶苏格拉底选择题。");
        }
        return { correct: true };
      } else {
        if (!sess.wrong_keys_current_step.includes(optionKey)) {
          sess.wrong_keys_current_step.push(optionKey);
        }
        sess.total_wrong_clicks += 1;
        sess.last_wrong_click_at = now;
        const dim = chosen.error_dim || "运算与符号粗心";
        this.error_matrix[dim] = (this.error_matrix[dim] || 0) + 1;
        sess.last_feedback = {
          type: chosen.is_out_of_syllabus ? "guard" : "wrong",
          key: optionKey,
          error_dim: dim,
          tex: chosen.feedback_tex,
        };
        this.logEvent(
          chosen.is_out_of_syllabus ? "防超纲拦截" : "错因诊断",
          "warn",
          `${curStep.stage} 误选 ${optionKey} → 捕捉【${dim}】`,
          "已弹出针对性反问并计入五维错因矩阵。"
        );
        if (sess.total_wrong_clicks >= 2) {
          this.pushEbbinghaus(prob, `苏格拉底误选 ${sess.total_wrong_clicks} 次`, "第 1 天复练");
        }
        return { correct: false };
      }
    }

    _chooseVariant(optionKey, draftStrokes) {
      const sess = this.active_session;
      const prob = this.getProblem(sess.problem_id);
      if (!sess.variant_unlocked || sess.variant_completed) return { ok: false };
      if (draftStrokes > sess.draft_strokes) {
        this.metrics.draft_stroke_total += draftStrokes - sess.draft_strokes;
        sess.draft_strokes = draftStrokes;
      }
      const isCorr = optionKey === prob.variant.correct_option;
      sess.variant_completed = true;
      sess.variant_chosen_key = optionKey;
      sess.variant_passed = isCorr;

      const kp = this.findKp(prob.kp_id);
      const oldM = kp ? kp.mastery : 0.5;
      const newM = updateBktMastery(oldM, isCorr, sess.total_wrong_clicks, true, false);
      if (kp) kp.mastery = newM;

      if (isCorr) {
        this.metrics.variant_verified_count += 1;
        sess.variant_feedback = `🏆 **变式一次选对（真掌握认证）！** ${prob.variant.explanation} 掌握度升至 **$${Math.round(newM * 100)}\\%$**！`;
        this.logEvent("真掌握认证", "success", `变式题独立选对（${optionKey}）`, `掌握度升至 ${Math.round(newM * 100)}%。`);
      } else {
        this.metrics.pseudo_mastery_count += 1;
        this.error_matrix["模型迁移卡壳"] += 1;
        this.pushEbbinghaus(prob, `变式误选 ${optionKey}（伪掌握！）`, "第 1/3/7 天重点锁死");
        sess.variant_feedback = `⚠️ **检出“伪掌握”预警**：你选了 **${optionKey}**，正确选项为 **${prob.variant.correct_option}**！${prob.variant.explanation}`;
        this.logEvent("伪掌握预警", "danger", `变式选错（选 ${optionKey}，应选 ${prob.variant.correct_option}）`, "已回撤掌握度并锁入靶向复练池！");
      }
      return { correct: isCorr };
    }

    async _callVisionLLM(promptText, imageDataUrl) {
      if (!this.llm_config.enabled || !this.llm_config.api_key || !imageDataUrl) return null;
      try {
        const url = this.llm_config.base_url.replace(/\/+$/, "") + "/chat/completions";
        const resp = await fetch(url, {
          method: "POST",
          headers: {
            "Content-Type": "application/json",
            Authorization: `Bearer ${this.llm_config.api_key}`,
          },
          body: JSON.stringify({
            model: this.llm_config.model || "gemini-2.5-flash",
            messages: [
              {
                role: "user",
                content: [
                  { type: "text", text: promptText },
                  { type: "image_url", image_url: { url: imageDataUrl } },
                ],
              },
            ],
            temperature: 0.2,
          }),
        });
        const data = await resp.json();
        return data.choices[0].message.content.trim();
      } catch (e) {
        return null;
      }
    }

    async _recognizeDraft(body) {
      const sess = this.active_session;
      const prob = this.getProblem(sess.problem_id);
      const strokes = Number(body.stroke_count || 0);
      if (strokes > sess.draft_strokes) {
        this.metrics.draft_stroke_total += strokes - sess.draft_strokes;
        sess.draft_strokes = strokes;
      }
      this.metrics.draft_ocr_count += 1;

      let lines = null;
      if (body.sample_id && prob.handwriting_samples) {
        const sp = prob.handwriting_samples.find((s) => s.id === body.sample_id);
        if (sp) lines = sp.ink_lines;
      }
      if (!lines && body.image_data_url && this.llm_config.enabled) {
        const out = await this._callVisionLLM(
          "识别图片中的手写数学等式，每行输出一步纯算式，不要解释。",
          body.image_data_url
        );
        if (out) {
          lines = out
            .split("\n")
            .map((s) => s.replace(/`/g, "").trim())
            .filter((s) => s.includes("="));
        }
      }

      if (lines && lines.length) {
        if (this.parent_config.grade_guardrail.startsWith("小学") && prob.id === "p2" && lines.join("").toLowerCase().includes("x")) {
          const rep = {
            ok: false,
            step_reports: [],
            message: "🚧 **手写草稿防超纲提醒**：识图发现草稿使用了未知数方程 $x$！当前锁定为【小学算术护栏】，请改用假设法破题！",
          };
          sess.last_draft_report = rep;
          this.logEvent("草稿识图", "warn", "草稿检出超纲方程", "已引导回小学算术假设法。");
          return rep;
        }
        if (prob.symbolic_eq) {
          const res = verifyDraftLinesJS(prob.symbolic_eq, lines);
          sess.last_draft_report = res;
          if (!res.ok && res.dimension) {
            this.error_matrix[res.dimension] = (this.error_matrix[res.dimension] || 0) + 1;
            this.logEvent("草稿识图", "warn", `草稿第 ${res.error_line} 行检出：${res.error_type}`, `归入【${res.dimension}】`);
          } else {
            this.logEvent("草稿识图", "success", "手写草稿逐行符号验算全对", "推导严谨等价！");
          }
          return res;
        }
      }

      if (strokes === 0 && !body.has_uploaded_image) {
        const rep = { ok: false, step_reports: [], message: "✍️ 画板还是空白的哦，请先用手指在方格纸上手写算式，或点击拍照上传草稿！" };
        sess.last_draft_report = rep;
        return rep;
      }

      const rep = {
        ok: true,
        step_reports: [],
        message: `📸 **已记录手写演算（共 ${strokes} 笔）**：动笔习惯很好！请对照上方苏格拉底卡片点选你算出的 A/B/C/D 选项！`,
      };
      sess.last_draft_report = rep;
      this.logEvent("草稿监测", "info", `采集到手机手写演算 ${strokes} 笔`, "动笔习惯良好。");
      return rep;
    }

    async _recognizeProblem(body) {
      if (body.new_kp_name && body.new_kp_name.trim()) {
        const kpId = `custom_kp_${Date.now()}`;
        this.knowledge_graph.push({
          kp_id: kpId,
          name: body.new_kp_name.trim(),
          grade: "拍题专题",
          prereq_id: null,
          mastery: 0.5,
          attempts: 0,
        });
        body.kp_id = kpId;
      }

      // 外部视觉大模型实时拍题 OCR
      if (!body.photo_preset && !body.stem && body.image_data_url && this.llm_config.enabled) {
        const rawJson = await this._callVisionLLM(
          '识别图片中的数学题并返回纯JSON：{"title":"标题","type":"geometry","stem":"带$...$公式的题干","answer":"答案","explanation":"解析"}',
          body.image_data_url
        );
        if (rawJson) {
          try {
            const parsed = JSON.parse(rawJson.replace(/```json|```/g, "").trim());
            Object.assign(body, parsed);
          } catch (e) {}
        }
      }

      const cid = `custom_${Date.now()}`;
      const presetKey = body.stem ? "" : body.photo_preset || "photo_pythagoras";
      let prob;

      if (presetKey && PHOTO_SAMPLES[presetKey]) {
        const tpl = JSON.parse(JSON.stringify(PHOTO_SAMPLES[presetKey]));
        prob = Object.assign(tpl, {
          id: cid,
          kp_id: body.kp_id || tpl.kp_id,
          is_custom: true,
        });
      } else {
        const stem = body.stem || "解方程：$$3(x - 2) + 1 = x + 9$$";
        const ans = body.answer || "7";
        const d = makeDistractors(ans);
        prob = {
          id: cid,
          title: body.title || `拍题入库：${stem.replace(/\$|\\[a-zA-Z]+/g, "").slice(0, 14)}`,
          grade_tag: "拍题识图专题",
          kp_id: body.kp_id || "alg_linear_eq_denom",
          type: body.type || "equation",
          is_custom: true,
          symbolic_eq: null,
          stem,
          answer: ans,
          correct_option: d.correct_option,
          final_options: d.options,
          explanation_tex: body.explanation || `标准答案为 **${d.correct_option}**（$${plainToTex(ans)}$）。`,
          handwriting_samples: [],
          mcq_steps: [
            {
              level: 1,
              stage: "L1 审题找突破口",
              prompt_tex: "观察题目条件，第一步最规范的破题策略应选？",
              options: [
                { key: "A", tex: "跳过限制条件直接猜特殊值", is_correct: false, error_dim: "审题漏看隐含条件", feedback_tex: "❌ 猜特殊值容易漏掉隐含限制！" },
                { key: "B", tex: "圈出核心等量关系与隐含条件，在下方手写板逐步列式化简", is_correct: true, feedback_tex: "✅ 审题方向完全正确！" },
                { key: "C", tex: "移项去括号时不管正负号", is_correct: false, error_dim: "运算与符号粗心", feedback_tex: "❌ 符号必须第一步核准！" },
                { key: "D", tex: "不打草稿直接心算蒙答案", is_correct: false, error_dim: "步骤书写不规范", feedback_tex: "❌ 请在手写画板演算后再选！" },
              ],
            },
            {
              level: 2,
              stage: "L2 演算终局选择",
              prompt_tex: "在手写板完成演算后，选出本题的正确结果：",
              options: d.options.map((o) => ({
                key: o.key,
                tex: o.tex,
                is_correct: o.key === d.correct_option,
                error_dim: "运算与符号粗心",
                feedback_tex: o.key === d.correct_option ? "🎉 演算正确！" : "❌ 再检查一下手写草稿的符号与系数！",
              })),
            },
          ],
          variant: {
            stem: `【当场复盘验真】独立确认本题正确结果选项为？`,
            options: d.options,
            correct_option: d.correct_option,
            explanation: `正确选项为 **${d.correct_option}**。`,
          },
        };
      }

      this.custom_problems[cid] = prob;
      this.selectProblem(cid, true);
      this.logEvent("拍题识图", "success", `新拍题入库：《${prob.title}》`, "已生成完整 ABCD 苏格拉底启发树。");
      return prob;
    }

    _assignExam(body) {
      const all = this.allProblems();
      let ids = body.problem_ids || [];
      if (body.strategy === "weak_targeted") {
        const kpScore = {};
        this.knowledge_graph.forEach((k) => (kpScore[k.kp_id] = k.mastery));
        ids = Object.values(all)
          .sort((a, b) => (kpScore[a.kp_id] || 0.5) - (kpScore[b.kp_id] || 0.5))
          .slice(0, 4)
          .map((p) => p.id);
      } else {
        ids = ids.filter((id) => all[id]);
      }
      if (!ids.length) throw new Error("请至少勾选 1 道题目");

      const durMin = Number(body.duration_minutes || 10);
      const useVar = Boolean(body.use_variants);
      const questions = ids.map((pid, i) => {
        const p = all[pid];
        const kp = this.findKp(p.kp_id);
        return {
          index: i + 1,
          problem_id: pid,
          title: p.title,
          kp_id: p.kp_id,
          kp_name: kp ? kp.name : p.grade_tag,
          type: p.type,
          stem: useVar ? p.variant.stem.replace(/【.*?】/g, "") : p.stem,
          options: useVar ? p.variant.options : p.final_options,
          correct_option: useVar ? p.variant.correct_option : p.correct_option,
          explanation_tex: useVar ? p.variant.explanation : p.explanation_tex,
        };
      });

      this.active_exam = {
        exam_id: `exam_${Date.now()}`,
        title: body.title || "家庭数学限时闭卷摸底测",
        duration_minutes: durMin,
        duration_sec: durMin * 60,
        started_at: Date.now() / 1000,
        created_at: nowDateTimeStr(),
        status: "in_progress",
        questions,
        report: null,
      };
      this.logEvent("安排测试", "warn", `已下发限时测：《${this.active_exam.title}》`, `共 ${questions.length} 题，苏格拉底提示已封存。`);
      return this.active_exam;
    }

    _submitExam(answersMap, elapsedSec) {
      const ex = this.active_exam;
      let correctCnt = 0;
      const exposed = [];
      const items = ex.questions.map((q) => {
        const sub = answersMap[String(q.index)] || {};
        const chosen = String(sub.chosen_option || "").toUpperCase();
        const strokes = Number(sub.strokes || 0);
        this.metrics.draft_stroke_total += strokes;
        const isCorr = Boolean(chosen) && chosen === q.correct_option;
        if (isCorr) correctCnt++;

        const noDraft = Boolean(chosen) && strokes === 0 && !sub.has_photo;
        if (noDraft) this.error_matrix["步骤书写不规范"] += 1;

        const kp = this.findKp(q.kp_id);
        const oldM = kp ? kp.mastery : 0.5;
        const newM = updateBktMastery(oldM, isCorr, 0, false, true);
        if (kp) kp.mastery = newM;

        if (!isCorr) {
          if (!exposed.includes(q.kp_name)) exposed.push(q.kp_name);
          this.error_matrix[q.type === "concept_trap" ? "审题漏看隐含条件" : "运算与符号粗心"] += 1;
          const pObj = this.allProblems()[q.problem_id];
          if (pObj) this.pushEbbinghaus(pObj, `限时测试失分`, "考后重点复练");
        }

        const cOpt = q.options.find((o) => o.key === chosen);
        const rOpt = q.options.find((o) => o.key === q.correct_option);
        return {
          index: q.index,
          problem_id: q.problem_id,
          title: q.title,
          kp_name: q.kp_name,
          stem: q.stem,
          chosen_key: chosen || "未选",
          chosen_tex: cOpt ? cOpt.tex : "（未作答）",
          correct_key: q.correct_option,
          correct_tex: rOpt ? rOpt.tex : q.correct_option,
          strokes,
          no_draft_warn: noDraft,
          explanation_tex: q.explanation_tex,
          is_correct: isCorr,
          kp_mastery_before: Math.round(oldM * 100),
          kp_mastery_after: Math.round(newM * 100),
        };
      });

      const total = ex.questions.length;
      const score = Math.round((100 * correctCnt) / Math.max(1, total));
      const rep = {
        exam_id: ex.exam_id,
        title: ex.title,
        submitted_at: nowTimeStr(),
        score,
        total_count: total,
        correct_count: correctCnt,
        wrong_count: total - correctCnt,
        used_sec: Number(elapsedSec || 60),
        exposed_kps: exposed,
        items,
      };
      ex.status = "graded";
      ex.report = rep;
      this.exam_history.unshift(rep);
      this.metrics.exams_completed_count = this.exam_history.length;
      this.logEvent("测评阅卷", score >= 80 ? "success" : "warn", `《${ex.title}》得分 ${score} 分`, `选对 ${correctCnt}/${total} 题。`);
      return rep;
    }

    buildBriefing() {
      const reds = this.knowledge_graph.filter((n) => n.mastery < 0.5);
      const greens = this.knowledge_graph.filter((n) => n.mastery >= 0.78);
      const traces = [];
      reds.forEach((rn) => {
        if (rn.prereq_id) {
          const pre = this.findKp(rn.prereq_id);
          if (pre) {
            traces.push({
              weak_kp: rn.name,
              weak_mastery: Math.round(rn.mastery * 100),
              action: `建议先回溯抽查前置考点《${pre.name}》`,
            });
          }
        }
      });
      const topErr = Object.entries(this.error_matrix).sort((a, b) => b[1] - a[1])[0];
      const praise =
        this.metrics.draft_stroke_total > 4
          ? `“今天在手机草稿画板上认真动笔演算了 ${this.metrics.draft_stroke_total} 笔，没有瞎蒙 ABCD，习惯特别棒！”`
          : "“今天跟着苏格拉底选择题一步步拆解难点，遇到错项能看懂错因及时纠正，继续加油！”";

      return {
        focus_minutes: this.metrics.session_focus_minutes,
        independent_rate: Math.round(
          (100 * this.metrics.independent_solve_count) / Math.max(1, this.metrics.problems_attempted)
        ),
        red_count: reds.length,
        green_count: greens.length,
        top_error_dim: topErr[0],
        top_error_count: topErr[1],
        prereq_traces: traces,
        praise_suggestion: praise,
      };
    }

    exportState() {
      const sess = this.active_session;
      const prob = this.getProblem(sess.problem_id);
      const steps = this.getActiveMcqSteps(prob);
      const curStep = !sess.main_solved && sess.step_idx < steps.length ? steps[sess.step_idx] : null;
      const catalog = Object.values(this.allProblems()).map((p) => ({
        id: p.id,
        title: p.title,
        grade_tag: p.grade_tag,
        kp_id: p.kp_id,
        type: p.type,
        stem: p.stem,
        is_custom: Boolean(p.is_custom),
      }));

      return {
        parent_config: this.parent_config,
        llm_enabled: Boolean(this.llm_config.enabled && this.llm_config.api_key),
        llm_model: this.llm_config.model,
        llm_base_url: this.llm_config.base_url,
        photo_presets: Object.entries(PHOTO_SAMPLES).map(([k, v]) => ({
          key: k,
          title: v.title,
          grade_tag: v.grade_tag,
          stem: v.stem,
        })),
        problems_catalog: catalog,
        current_problem: {
          id: prob.id,
          title: prob.title,
          grade_tag: prob.grade_tag,
          stem: prob.stem,
          type: prob.type,
          is_custom: Boolean(prob.is_custom),
          step_labels: steps.map((s) => s.stage),
          handwriting_samples: prob.handwriting_samples || [],
          explanation_tex: prob.explanation_tex,
          variant: sess.variant_unlocked ? prob.variant : null,
        },
        session: Object.assign({}, sess, { current_step: curStep }),
        active_exam: this.active_exam,
        exam_history: this.exam_history,
        knowledge_graph: this.knowledge_graph,
        error_matrix: this.error_matrix,
        ebbinghaus_queue: this.ebbinghaus_queue,
        metrics: this.metrics,
        telemetry_logs: this.telemetry_logs,
        parent_briefing: this.buildBriefing(),
      };
    }
  }

  global.LocalTutorEngine = new LocalTutorEngine();
})(window);
