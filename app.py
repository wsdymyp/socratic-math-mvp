#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
「数智伴学」零打字家庭数学苏格拉底 ABCD 伴学、拍题/手写草稿识图与限时测评服务端
零外部依赖：Python 标准库 http.server + sqlite3 + urllib.request + math_engine
"""

import copy
import datetime
import json
import os
import re
import sqlite3
import time
import urllib.error
import urllib.request
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from typing import Any, Dict, List, Optional
from urllib.parse import urlparse

from math_engine import (
    BKTEngine,
    CURRICULUM_PROBLEMS,
    INITIAL_KNOWLEDGE_GRAPH,
    PHOTO_WORKSHEET_SAMPLES,
    SymbolicStepVerifier,
    build_autonomous_problem,
    plain_math_to_tex,
)

BASE_DIR = Path(__file__).resolve().parent
STATIC_DIR = BASE_DIR / "static"
DB_PATH = BASE_DIR / "tutor_mvp.db"


def now_str() -> str:
    return datetime.datetime.now().strftime("%H:%M:%S")


def datetime_str() -> str:
    return datetime.datetime.now().strftime("%Y-%m-%d %H:%M")


class TutorStateStore:
    """持久化与内存协同的双端（孩子零打字触控端 + 家长全域学情管控端）状态中心"""

    def __init__(self, db_path: Path):
        self.db_path = db_path
        self._init_db()
        self.reset_to_demo_seed(keep_llm=True, keep_custom=True)

    def _init_db(self) -> None:
        conn = sqlite3.connect(str(self.db_path))
        cur = conn.cursor()
        cur.execute(
            """
            CREATE TABLE IF NOT EXISTS telemetry_events (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                ts TEXT NOT NULL,
                category TEXT NOT NULL,
                severity TEXT NOT NULL,
                title TEXT NOT NULL,
                detail TEXT NOT NULL
            )
            """
        )
        cur.execute(
            """
            CREATE TABLE IF NOT EXISTS custom_problems_v3 (
                id TEXT PRIMARY KEY,
                data_json TEXT NOT NULL,
                created_at TEXT NOT NULL
            )
            """
        )
        cur.execute(
            """
            CREATE TABLE IF NOT EXISTS custom_kps (
                kp_id TEXT PRIMARY KEY,
                data_json TEXT NOT NULL
            )
            """
        )
        cur.execute(
            """
            CREATE TABLE IF NOT EXISTS exam_records_v3 (
                exam_id TEXT PRIMARY KEY,
                report_json TEXT NOT NULL,
                created_at TEXT NOT NULL
            )
            """
        )
        conn.commit()
        conn.close()

    def _load_persisted_custom_data(self) -> None:
        self.custom_problems: Dict[str, Dict[str, Any]] = {}
        self.exam_history: List[Dict[str, Any]] = []
        conn = sqlite3.connect(str(self.db_path))
        cur = conn.cursor()

        for row in cur.execute("SELECT kp_id, data_json FROM custom_kps"):
            try:
                kp_obj = json.loads(row[1])
                if not any(k["kp_id"] == kp_obj["kp_id"] for k in self.knowledge_graph):
                    self.knowledge_graph.append(kp_obj)
            except Exception:
                pass

        for row in cur.execute("SELECT id, data_json FROM custom_problems_v3 ORDER BY created_at ASC"):
            try:
                p_obj = json.loads(row[1])
                if p_obj.get("mcq_steps"):
                    self.custom_problems[row[0]] = p_obj
            except Exception:
                pass

        for row in cur.execute("SELECT exam_id, report_json FROM exam_records_v3 ORDER BY created_at DESC LIMIT 15"):
            try:
                self.exam_history.append(json.loads(row[1]))
            except Exception:
                pass

        conn.close()

    def reset_to_demo_seed(self, keep_llm: bool = True, keep_custom: bool = True) -> None:
        prev_llm = getattr(self, "llm_config", None) if keep_llm else None
        self.llm_config: Dict[str, str] = prev_llm or {
            "enabled": "",
            "base_url": "https://generativelanguage.googleapis.com/v1beta/openai",
            "api_key": "",
            "model": "gemini-2.5-flash",
        }

        self.parent_config: Dict[str, Any] = {
            "grade_guardrail": "小学五年级（人教版·算术思维护栏）",
            "tutor_mode": "strict",
            "anti_rush_seconds": 4,  # 弹出新选择题后前 4 秒防盲猜秒选阈值
            "daily_limit_minutes": 45,
        }

        self.knowledge_graph: List[Dict[str, Any]] = copy.deepcopy(INITIAL_KNOWLEDGE_GRAPH)

        self.error_matrix: Dict[str, int] = {
            "概念公式遗忘": 2,
            "审题漏看隐含条件": 3,
            "模型迁移卡壳": 4,
            "运算与符号粗心": 5,
            "步骤书写不规范": 2,
        }

        self.ebbinghaus_queue: List[Dict[str, Any]] = [
            {
                "id": "eb_1",
                "title": "含参一元一次方程最高次系数不为0限制",
                "kp_name": "含参方程与分式隐含限制条件",
                "reason": "L1 误选漏看系数限制项",
                "schedule_tag": "第 1 天复练（今日必清）",
                "status": "待核销",
                "stem": "若 $(k - 4)x^{|k| - 3} + 12 = 0$ 是关于 $x$ 的一元一次方程，求 $x$ 的值。",
                "answer": "3/2",
            },
            {
                "id": "eb_2",
                "title": "三角形中线倍长构造 SAS 全等求范围",
                "kp_name": "全等三角形·倍长中线与折叠模型",
                "reason": "模型迁移卡壳（不会添辅助线）",
                "schedule_tag": "第 3 天复练（周末靶向卷）",
                "status": "待核销",
                "stem": "在 $\\triangle ABC$ 中，$AB = 9$，$AC = 5$，$AD$ 为 $BC$ 边中线，求 $AD$ 的取值范围。",
                "answer": "2 < AD < 7",
            },
        ]

        self.metrics: Dict[str, Any] = {
            "session_focus_minutes": 18,
            "problems_attempted": 3,
            "independent_solve_count": 2,
            "blind_guess_intercept_count": 0,
            "draft_stroke_total": 0,
            "draft_ocr_count": 0,
            "variant_verified_count": 1,
            "pseudo_mastery_count": 0,
            "exams_completed_count": 0,
        }

        self.active_exam: Optional[Dict[str, Any]] = None
        self.telemetry_logs: List[Dict[str, Any]] = []

        conn = sqlite3.connect(str(self.db_path))
        conn.execute("DELETE FROM telemetry_events")
        if not keep_custom:
            conn.execute("DELETE FROM custom_problems_v3")
            conn.execute("DELETE FROM custom_kps")
            conn.execute("DELETE FROM exam_records_v3")
        conn.commit()
        conn.close()

        self._load_persisted_custom_data()
        self.metrics["exams_completed_count"] = len(self.exam_history)
        self.select_problem("p1", initial=True)

        self.log_event(
            "系统就绪",
            "info",
            "零打字触控伴学端（ABCD 苏格拉底 + 手写草稿识图）已就绪",
            f"当前题库共 {len(CURRICULUM_PROBLEMS) + len(self.custom_problems)} 题，学生全程仅需手写打草稿 + 点选 A/B/C/D。",
        )

    def log_event(self, category: str, severity: str, title: str, detail: str) -> None:
        ts = now_str()
        item = {
            "ts": ts,
            "category": category,
            "severity": severity,
            "title": title,
            "detail": detail,
        }
        self.telemetry_logs.insert(0, item)
        self.telemetry_logs = self.telemetry_logs[:45]
        try:
            conn = sqlite3.connect(str(self.db_path))
            conn.execute(
                "INSERT INTO telemetry_events (ts, category, severity, title, detail) VALUES (?, ?, ?, ?, ?)",
                (ts, category, severity, title, detail),
            )
            conn.commit()
            conn.close()
        except Exception:
            pass

    def all_problems_dict(self) -> Dict[str, Dict[str, Any]]:
        merged = dict(CURRICULUM_PROBLEMS)
        merged.update(self.custom_problems)
        return merged

    def get_problem(self, pid: str) -> Dict[str, Any]:
        if pid in self.custom_problems:
            return self.custom_problems[pid]
        return CURRICULUM_PROBLEMS[pid]

    def _get_active_mcq_steps(self, prob: Dict[str, Any]) -> List[Dict[str, Any]]:
        if prob["id"] == "p2":
            if self.parent_config["grade_guardrail"].startswith("小学"):
                return prob["mcq_steps_elementary"]
            return prob["mcq_steps_middle"]
        return prob["mcq_steps"]

    def _find_kp(self, kp_id: str) -> Optional[Dict[str, Any]]:
        for node in self.knowledge_graph:
            if node["kp_id"] == kp_id:
                return node
        return None

    def _push_ebbinghaus(self, prob: Dict[str, Any], reason: str, schedule_tag: str) -> None:
        kp = self._find_kp(prob["kp_id"])
        kp_name = kp["name"] if kp else prob["grade_tag"]
        existing_titles = {item["title"] for item in self.ebbinghaus_queue}
        if prob["title"] not in existing_titles:
            v_stem = prob["variant"]["stem"].replace("【当场变式验真】", "").replace("【当场复盘验真】", "").replace("【当场变式验真 · 无提示独立点选】", "")
            self.ebbinghaus_queue.insert(
                0,
                {
                    "id": f"eb_{int(time.time() * 1000)}",
                    "title": prob["title"],
                    "kp_name": kp_name,
                    "reason": reason,
                    "schedule_tag": schedule_tag,
                    "status": "待核销",
                    "stem": v_stem,
                    "answer": prob["variant"]["correct_option"],
                },
            )

    def select_problem(self, pid: str, initial: bool = False) -> Dict[str, Any]:
        prob = self.get_problem(pid)
        self.active_session: Dict[str, Any] = {
            "problem_id": pid,
            "step_idx": 0,  # 当前处在苏格拉底第几步 (0-based)
            "step_started_at": time.time(),
            "last_wrong_click_at": 0.0,
            "wrong_keys_current_step": [],  # 当前步已选错的选项如 ["A"]
            "last_feedback": None,  # {"is_correct": False, "key": "A", "tex": "..."}
            "completed_history": [],  # 已通关的步骤记录
            "total_wrong_clicks": 0,
            "draft_strokes": 0,
            "last_draft_report": None,
            "main_solved": False,
            "variant_unlocked": False,
            "variant_completed": False,
            "variant_chosen_key": None,
            "variant_passed": None,
            "variant_feedback": None,
        }
        if not initial:
            self.log_event(
                "题目切换",
                "info",
                f"切换至题目：《{prob['title']}》",
                f"已加载 L1~L{len(self._get_active_mcq_steps(prob))} 苏格拉底 A/B/C/D 选择题树。",
            )
        return prob

    # ==================== 核心交互 1：苏格拉底 A / B / C / D 选项点击与防盲猜风控 ====================

    def choose_socratic_option(
        self,
        option_key: str,
        client_step_elapsed: Optional[float] = None,
        draft_strokes: int = 0,
    ) -> Dict[str, Any]:
        sess = self.active_session
        prob = self.get_problem(sess["problem_id"])
        steps = self._get_active_mcq_steps(prob)

        if draft_strokes > sess["draft_strokes"]:
            delta = draft_strokes - sess["draft_strokes"]
            sess["draft_strokes"] = draft_strokes
            self.metrics["draft_stroke_total"] += delta

        if sess["main_solved"] or sess["step_idx"] >= len(steps):
            return {"ok": True, "already_solved": True}

        now = time.time()
        elapsed = (
            float(client_step_elapsed)
            if client_step_elapsed is not None
            else (now - sess["step_started_at"])
        )
        anti_rush = int(self.parent_config["anti_rush_seconds"])

        # 风控 1：新题弹出秒选盲猜拦截（或刚点错不到 3 秒又乱点下一个选项）
        rapid_retry = (now - sess["last_wrong_click_at"]) < 2.8 and len(sess["wrong_keys_current_step"]) > 0
        if (anti_rush > 0 and elapsed < anti_rush and len(sess["wrong_keys_current_step"]) == 0) or rapid_retry:
            self.metrics["blind_guess_intercept_count"] += 1
            wait_s = 3 if rapid_retry else max(1, int(round(anti_rush - elapsed)))
            guard_msg = (
                "⏳ **防连蒙乱点保护**：刚点错不到 $3$ 秒就急着猜下一个选项啦！请先仔细读一下上方的红色错因提示再选！"
                if rapid_retry
                else f"⏳ **防秒选盲猜保护**：新问题刚出现不到 ${int(elapsed)}$ 秒就选啦！请先看清 A/B/C/D 的公式细节（还需审题 ${wait_s}$ 秒）。"
            )
            sess["last_feedback"] = {
                "type": "guard",
                "key": option_key,
                "tex": guard_msg,
            }
            self.log_event(
                "行为风控",
                "danger" if rapid_retry else "warn",
                "拦截“连点盲猜 ABCD”行为" if rapid_retry else f"拦截“未审题秒选”行为（仅 {elapsed:.1f}s）",
                "系统已临时冻结选项以阻止穷举蒙答案，引导孩子看清选项或在手写板演算。",
            )
            return {"ok": True, "blocked": True, "cooldown_sec": wait_s, "message": guard_msg}

        cur_step = steps[sess["step_idx"]]
        chosen_opt = next((o for o in cur_step["options"] if o["key"] == option_key), None)
        if not chosen_opt:
            return {"ok": False, "error": "无效的选项"}

        # 情况 A：选对当前苏格拉底步骤！
        if chosen_opt["is_correct"]:
            sess["completed_history"].append(
                {
                    "level": cur_step["level"],
                    "stage": cur_step["stage"],
                    "prompt_tex": cur_step["prompt_tex"],
                    "chosen_key": chosen_opt["key"],
                    "chosen_tex": chosen_opt["tex"],
                    "feedback_tex": chosen_opt["feedback_tex"],
                    "wrong_attempts": len(sess["wrong_keys_current_step"]),
                }
            )
            sess["step_idx"] += 1
            sess["wrong_keys_current_step"] = []
            sess["step_started_at"] = time.time()
            sess["last_wrong_click_at"] = 0.0
            sess["last_feedback"] = {
                "type": "correct",
                "key": chosen_opt["key"],
                "tex": chosen_opt["feedback_tex"],
            }

            # 检查是否已走完最后一步（母题通关！）
            if sess["step_idx"] >= len(steps):
                sess["main_solved"] = True
                sess["variant_unlocked"] = True
                self.metrics["problems_attempted"] += 1
                if sess["total_wrong_clicks"] == 0:
                    self.metrics["independent_solve_count"] += 1

                kp = self._find_kp(prob["kp_id"])
                old_m = kp["mastery"] if kp else 0.5
                new_m, tag = BKTEngine.update_mastery(
                    old_m, True, wrong_option_clicks=sess["total_wrong_clicks"], is_variant_check=False
                )
                if kp:
                    kp["mastery"] = new_m
                    kp["attempts"] += 1
                    kp["last_practiced_days_ago"] = 0

                draft_note = (
                    f"手写草稿动笔 {sess['draft_strokes']} 笔"
                    if sess["draft_strokes"] > 0
                    else "未在草稿板动笔（纯心算点选）"
                )
                self.log_event(
                    "母题通关",
                    "success",
                    f"完成苏格拉底引导：《{prob['title']}》（{tag}）",
                    f"{draft_note} ｜ 考点【{kp['name'] if kp else ''}】掌握度 {int(old_m*100)}% → {int(new_m*100)}%，已弹出变式 ABCD 验真！",
                )
            else:
                self.log_event(
                    "启发推进",
                    "info",
                    f"通过 {cur_step['stage']}（选 {chosen_opt['key']}）",
                    f"已自动推进至下一阶苏格拉底选择题（L{sess['step_idx'] + 1}）。",
                )

            return {"ok": True, "correct": True}

        # 情况 B：选错干扰项（精准诊断错因或触发防超纲护栏！）
        else:
            if option_key not in sess["wrong_keys_current_step"]:
                sess["wrong_keys_current_step"].append(option_key)
            sess["total_wrong_clicks"] += 1
            sess["last_wrong_click_at"] = now

            err_dim = chosen_opt.get("error_dim") or "运算与符号粗心"
            self.error_matrix[err_dim] = self.error_matrix.get(err_dim, 0) + 1

            is_out = bool(chosen_opt.get("is_out_of_syllabus"))
            sess["last_feedback"] = {
                "type": "guard" if is_out else "wrong",
                "key": option_key,
                "error_dim": err_dim,
                "tex": chosen_opt["feedback_tex"],
            }

            if is_out:
                self.log_event(
                    "防超纲拦截",
                    "warn",
                    f"拦截超纲选项 {option_key}（小学护栏禁用初中方程组）",
                    "孩子尝试选择超纲方程解法，系统已锁定小学算术假设法路径。",
                )
            else:
                self.log_event(
                    "错因诊断",
                    "warn",
                    f"{cur_step['stage']} 误选 {option_key} → 捕捉【{err_dim}】",
                    f"干扰项诊断反馈已弹出，累计错选 {sess['total_wrong_clicks']} 次。",
                )

            if sess["total_wrong_clicks"] >= 2:
                self._push_ebbinghaus(
                    prob,
                    f"苏格拉底引导误选 {sess['total_wrong_clicks']} 次（暴露【{err_dim}】）",
                    "第 1 天复练（明日必清）",
                )

            return {"ok": True, "correct": False, "error_dim": err_dim}

    # ==================== 核心交互 2：同构变式题 A / B / C / D 独立验真 ====================

    def choose_variant_option(self, option_key: str, draft_strokes: int = 0) -> Dict[str, Any]:
        sess = self.active_session
        prob = self.get_problem(sess["problem_id"])
        if not sess["variant_unlocked"] or sess["variant_completed"]:
            return {"ok": False, "error": "变式题尚未解锁或已完成"}

        if draft_strokes > sess["draft_strokes"]:
            self.metrics["draft_stroke_total"] += draft_strokes - sess["draft_strokes"]
            sess["draft_strokes"] = draft_strokes

        var = prob["variant"]
        is_correct = option_key == var["correct_option"]
        sess["variant_completed"] = True
        sess["variant_chosen_key"] = option_key
        sess["variant_passed"] = is_correct

        kp = self._find_kp(prob["kp_id"])
        old_m = kp["mastery"] if kp else 0.5
        new_m, _ = BKTEngine.update_mastery(
            old_m, is_correct, wrong_option_clicks=sess["total_wrong_clicks"], is_variant_check=True
        )
        if kp:
            kp["mastery"] = new_m
            kp["last_practiced_days_ago"] = 0

        if is_correct:
            self.metrics["variant_verified_count"] += 1
            sess["variant_feedback"] = (
                f"🏆 **变式验真一次选对（真掌握认证）！** {var['explanation']} "
                f"考点掌握度已跃升至 **${int(new_m*100)}\\%$**！"
            )
            self.log_event(
                "真掌握认证",
                "success",
                f"变式题独立选对（选 {option_key}）！",
                f"考点【{kp['name'] if kp else ''}】BKT 掌握度升至 {int(new_m*100)}%。",
            )
        else:
            self.metrics["pseudo_mastery_count"] += 1
            self.error_matrix["模型迁移卡壳"] += 1
            self._push_ebbinghaus(
                prob,
                f"母题通关但同构变式题误选 {option_key}（伪掌握预警！）",
                "第 1/3/7 天艾宾浩斯重点锁死",
            )
            sess["variant_feedback"] = (
                f"⚠️ **检出“伪掌握”预警**：你选了 **{option_key}**，但正确选项是 **{var['correct_option']}**！\n"
                f"解析：{var['explanation']}\n系统已自动将该题锁入右侧**【周末 15 分钟靶向清零卷】**！"
            )
            self.log_event(
                "伪掌握预警",
                "danger",
                f"变式题选错（误选 {option_key}，应选 {var['correct_option']}）",
                f"母题靠引导通过但变式失分，已回撤掌握度至 {int(new_m*100)}% 并锁入艾宾浩斯复练池！",
            )

        return {"ok": True, "correct": is_correct}

    # ==================== 核心交互 3：拍题图片识别 & 手写草稿画板 OCR 识别 ====================

    def _call_vision_llm(self, prompt_text: str, image_data_url: str) -> Optional[str]:
        if not self.llm_config.get("enabled") or not self.llm_config.get("api_key") or not image_data_url:
            return None
        url = self.llm_config["base_url"].rstrip("/") + "/chat/completions"
        payload = json.dumps(
            {
                "model": self.llm_config.get("model", "gemini-2.5-flash"),
                "messages": [
                    {
                        "role": "user",
                        "content": [
                            {"type": "text", "text": prompt_text},
                            {"type": "image_url", "image_url": {"url": image_data_url}},
                        ],
                    }
                ],
                "temperature": 0.2,
                "max_tokens": 900,
            }
        ).encode("utf-8")
        req = urllib.request.Request(
            url,
            data=payload,
            headers={
                "Content-Type": "application/json",
                "Authorization": f"Bearer {self.llm_config['api_key']}",
            },
            method="POST",
        )
        try:
            with urllib.request.urlopen(req, timeout=18) as resp:
                data = json.loads(resp.read().decode("utf-8"))
                return data["choices"][0]["message"]["content"].strip()
        except Exception as e:
            self.log_event("视觉引擎回退", "warn", "外部多模态 API 调用失败，已使用内置离线识图引擎", str(e))
            return None

    def recognize_handwriting_draft(self, payload: Dict[str, Any]) -> Dict[str, Any]:
        sess = self.active_session
        prob = self.get_problem(sess["problem_id"])
        sample_id = payload.get("sample_id")
        stroke_count = int(payload.get("stroke_count") or 0)
        image_data_url = payload.get("image_data_url") or ""
        has_uploaded_img = bool(payload.get("has_uploaded_image"))

        if stroke_count > sess["draft_strokes"]:
            self.metrics["draft_stroke_total"] += stroke_count - sess["draft_strokes"]
            sess["draft_strokes"] = stroke_count
        self.metrics["draft_ocr_count"] += 1

        # 1. 若点击了高仿真手写草稿样张，提取对应手写笔迹行并运行符号逐行验算
        recognized_lines: Optional[List[str]] = None
        if sample_id:
            for sp in prob.get("handwriting_samples", []):
                if sp["id"] == sample_id:
                    recognized_lines = sp["ink_lines"]
                    break

        # 2. 若启用了外部多模态视觉大模型且有真实手写画布/图片，直接做真实手写公式 OCR！
        if recognized_lines is None and image_data_url and self.llm_config.get("enabled") and self.llm_config.get("api_key"):
            ocr_prompt = (
                "请识别这张学生数学手写草稿图中的全部算式步骤。"
                "只输出识别到的纯数学等式，每行一步（例如 2(2x-1)-6=3(x+2)），不要输出任何多余解释文字。"
            )
            vlm_out = self._call_vision_llm(ocr_prompt, image_data_url)
            if vlm_out:
                cleaned = [
                    ln.strip(" `")
                    for ln in vlm_out.splitlines()
                    if ln.strip() and ("=" in ln or "+" in ln or "-" in ln or "x" in ln.lower())
                ]
                if cleaned:
                    recognized_lines = cleaned

        # 3. 执行防超纲与符号等价逐行诊断
        if recognized_lines:
            joined = "\n".join(recognized_lines)
            if (
                self.parent_config["grade_guardrail"].startswith("小学")
                and prob["id"] == "p2"
                and "x" in joined.lower()
            ):
                rep = {
                    "ok": False,
                    "status": "guardrail_blocked",
                    "recognized_tex_lines": [plain_math_to_tex(ln) for ln in recognized_lines],
                    "step_reports": [],
                    "message": (
                        "🚧 **手写草稿防超纲提醒**：识图发现你在草稿上写了未知数方程 $4x + 2(35 - x) = 94$！"
                        "当前家长端锁定为【小学五年级·算术护栏】，请在上方点选 **假设法** 选项破题！"
                    ),
                }
                sess["last_draft_report"] = rep
                self.log_event("草稿识图", "warn", "手写草稿检出超纲方程列式", "已提醒改用小学同步算术假设法。")
                return rep

            if prob.get("symbolic_eq"):
                res = SymbolicStepVerifier.verify_draft_lines(prob["symbolic_eq"], joined)
                res["recognized_tex_lines"] = [plain_math_to_tex(ln) for ln in recognized_lines]
                sess["last_draft_report"] = res
                if not res["ok"] and res.get("dimension"):
                    dim = res["dimension"]
                    self.error_matrix[dim] = self.error_matrix.get(dim, 0) + 1
                    self.log_event(
                        "草稿识图",
                        "warn",
                        f"手写草稿第 {res.get('error_line', '?')} 行检出：{res.get('error_type', dim)}",
                        f"OCR 识别笔迹并归入【{dim}】，已引导孩子核对出错行。",
                    )
                else:
                    self.log_event(
                        "草稿识图",
                        "success",
                        f"手写草稿识图逐行验算全对（共 {len(recognized_lines)} 行）",
                        "手写推导严谨规范！",
                    )
                return res

        # 4. 离线自由手写画板笔迹感知反馈
        if stroke_count == 0 and not has_uploaded_img:
            return {
                "ok": False,
                "status": "empty",
                "step_reports": [],
                "message": "✍️ 草稿画板目前还是空白的哦！请用手指/鼠标在方格板上写下演算过程，或点击上方【拍手写草稿样张 / 上传照片】！",
            }

        steps = self._get_active_mcq_steps(prob)
        cur_idx = min(sess["step_idx"], len(steps) - 1)
        hint_tip = steps[cur_idx]["stage"]
        rep = {
            "ok": True,
            "status": "ink_logged",
            "recognized_tex_lines": [],
            "step_reports": [],
            "message": (
                f"📸 **手写草稿已记录**（共采集手写演算 **{stroke_count} 笔**）：动笔习惯非常棒！"
                f"请对照当前【{hint_tip}】的 A/B/C/D 选项选出你算出的对应结果吧！"
                + ("（提示：若在顶部接入多模态视觉 API Key，可直接将任意自由手写字迹实时 OCR 转为 LaTeX 逐行批改！）" if not self.llm_config.get("enabled") else "")
            ),
        }
        sess["last_draft_report"] = rep
        self.log_event(
            "草稿监测",
            "info",
            f"采集到孩子手写打草稿演算（共 {stroke_count} 笔）",
            "动笔习惯良好，未出现空草稿盲猜现象。",
        )
        return rep

    def recognize_problem_photo(self, payload: Dict[str, Any]) -> Dict[str, Any]:
        """拍题图片识别入库：支持练习册实拍样张一键识别、外部多模态大模型实拍 OCR 及家长微调入库"""
        preset_key = payload.get("photo_preset")
        image_data_url = payload.get("image_data_url") or ""

        # 若启用了外部多模态视觉大模型且上传了真实题目图（非预设样张），调用 VLM 自动拆解出 TeX + ABCD 苏格拉底树
        if not preset_key and image_data_url and self.llm_config.get("enabled") and self.llm_config.get("api_key"):
            vlm_prompt = (
                "请识别图片中的数学题，并以纯 JSON 格式返回（不要加 ```json 代码块）：\n"
                '{"title":"简短标题","type":"equation或geometry或word_problem或concept_trap",'
                '"stem":"完整题目文本，所有数学公式必须用 $...$ 包裹为标准LaTeX",'
                '"answer":"最终简短答案","explanation":"标准LaTeX解析",'
                '"final_options":[{"key":"A","tex":"$...$"},{"key":"B","tex":"$...$"},{"key":"C","tex":"$...$"},{"key":"D","tex":"$...$"}],'
                '"correct_option":"正确选项字母如B"}'
            )
            raw_json = self._call_vision_llm(vlm_prompt, image_data_url)
            if raw_json:
                try:
                    clean_j = re.sub(r"^```(?:json)?|```$", "", raw_json.strip(), flags=re.MULTILINE).strip()
                    parsed_vlm = json.loads(clean_j)
                    parsed_vlm["kp_id"] = payload.get("kp_id") or "alg_linear_eq_denom"
                    parsed_vlm["new_kp_name"] = payload.get("new_kp_name") or ""
                    prob = self.create_custom_problem(parsed_vlm)
                    return {"ok": True, "mode": "vlm_ocr", "problem": prob}
                except Exception:
                    pass

        # 离线模式：若上传了本地照片但未配多模态 Key，且未传自定义题干，默认识别演示或采用传入字段
        if not preset_key and not payload.get("stem"):
            payload["photo_preset"] = "photo_pythagoras"

        prob = self.create_custom_problem(payload)
        return {"ok": True, "mode": "preset_or_custom", "problem": prob}

    def create_custom_problem(self, payload: Dict[str, Any]) -> Dict[str, Any]:
        new_kp_name = (payload.get("new_kp_name") or "").strip()
        new_kp_grade = (payload.get("grade_tag") or "拍题拓展考点").strip()
        if new_kp_name:
            kp_id = f"custom_kp_{int(time.time() * 1000)}"
            kp_obj = {
                "kp_id": kp_id,
                "name": new_kp_name,
                "grade": new_kp_grade[:10],
                "chapter": "拍题识图专题",
                "prereq_id": None,
                "mastery": 0.50,
                "attempts": 0,
                "last_practiced_days_ago": 0,
            }
            self.knowledge_graph.append(kp_obj)
            payload["kp_id"] = kp_id
            conn = sqlite3.connect(str(self.db_path))
            conn.execute(
                "INSERT OR REPLACE INTO custom_kps (kp_id, data_json) VALUES (?, ?)",
                (kp_id, json.dumps(kp_obj, ensure_ascii=False)),
            )
            conn.commit()
            conn.close()

        cid = f"custom_{int(time.time() * 1000)}"
        prob = build_autonomous_problem(payload, cid)
        self.custom_problems[cid] = prob

        conn = sqlite3.connect(str(self.db_path))
        conn.execute(
            "INSERT OR REPLACE INTO custom_problems_v3 (id, data_json, created_at) VALUES (?, ?, ?)",
            (cid, json.dumps(prob, ensure_ascii=False), datetime_str()),
        )
        conn.commit()
        conn.close()

        if payload.get("select_immediately", True):
            self.select_problem(cid)

        self.log_event(
            "拍题识图",
            "success",
            f"拍题识别成功并生成 ABCD 苏格拉底树：《{prob['title']}》",
            f"共生成 {len(prob['mcq_steps'])} 阶启发选择题 + 1 道同构变式选择题，学生全程无需打字即可作答。",
        )
        return prob

    def delete_custom_problem(self, pid: str) -> None:
        if pid in self.custom_problems:
            title = self.custom_problems[pid]["title"]
            del self.custom_problems[pid]
            conn = sqlite3.connect(str(self.db_path))
            conn.execute("DELETE FROM custom_problems_v3 WHERE id = ?", (pid,))
            conn.commit()
            conn.close()
            if self.active_session.get("problem_id") == pid:
                self.select_problem("p1")
            self.log_event("题库管理", "info", f"已删除题目：《{title}》", "本地持久化题库已更新。")

    # ==================== 安排限时测试（全 ABCD 点选 + 手写草稿动笔监测） ====================

    def assign_exam(self, payload: Dict[str, Any]) -> Dict[str, Any]:
        title = (payload.get("title") or "").strip() or "家庭数学阶段摸底限时测"
        duration_min = max(1, min(120, int(payload.get("duration_minutes") or 15)))
        strategy = payload.get("strategy") or "manual"
        use_variants = bool(payload.get("use_variants", False))
        selected_ids: List[str] = payload.get("problem_ids") or []

        all_probs = self.all_problems_dict()
        if strategy == "weak_targeted":
            kp_score = {k["kp_id"]: k["mastery"] for k in self.knowledge_graph}
            sorted_p = sorted(all_probs.values(), key=lambda p: kp_score.get(p["kp_id"], 0.5))
            selected_ids = [p["id"] for p in sorted_p[: min(4, len(sorted_p))]]
        elif strategy == "comprehensive":
            selected_ids = list(all_probs.keys())[: min(6, len(all_probs))]
        else:
            selected_ids = [pid for pid in selected_ids if pid in all_probs]

        if not selected_ids:
            raise ValueError("请至少勾选 1 道测试题目")

        questions = []
        for idx, pid in enumerate(selected_ids, start=1):
            p = all_probs[pid]
            kp = self._find_kp(p["kp_id"])
            if use_variants and p.get("variant"):
                v = p["variant"]
                q_stem = v["stem"].replace("【当场变式验真】", "").replace("【当场复盘验真】", "").replace("【当场变式验真 · 无提示独立点选】", "").strip()
                q_opts = v["options"]
                q_corr = v["correct_option"]
                q_exp = v["explanation"]
            else:
                q_stem = p["stem"]
                q_opts = p["final_options"]
                q_corr = p["correct_option"]
                q_exp = p["explanation_tex"]

            questions.append(
                {
                    "index": idx,
                    "problem_id": pid,
                    "title": p["title"],
                    "kp_id": p["kp_id"],
                    "kp_name": kp["name"] if kp else p["grade_tag"],
                    "type": p["type"],
                    "stem": q_stem,
                    "options": q_opts,
                    "correct_option": q_corr,
                    "explanation_tex": q_exp,
                }
            )

        exam_id = f"exam_{int(time.time())}"
        self.active_exam = {
            "exam_id": exam_id,
            "title": title,
            "duration_minutes": duration_min,
            "duration_sec": duration_min * 60,
            "started_at": time.time(),
            "created_at": datetime_str(),
            "use_variants": use_variants,
            "status": "in_progress",
            "questions": questions,
            "student_drafts": {},  # str(index) -> {"chosen_option": "B", "strokes": 12}
            "report": None,
        }

        self.log_event(
            "安排测试",
            "warn",
            f"已下发闭卷测试：《{title}》（共 {len(questions)} 题，限时 {duration_min} 分钟）",
            "孩子端已切换为【手写草稿演算 + ABCD 选择题考场】，苏格拉底提示已封存。",
        )
        return self.active_exam

    def submit_exam(self, answers_map: Dict[str, Any], client_elapsed_sec: Optional[int] = None) -> Dict[str, Any]:
        if not self.active_exam:
            raise ValueError("当前没有进行中的测试")
        if self.active_exam["status"] == "graded" and self.active_exam["report"]:
            return self.active_exam["report"]

        exam = self.active_exam
        used_sec = (
            int(client_elapsed_sec)
            if client_elapsed_sec is not None
            else max(1, int(time.time() - exam["started_at"]))
        )

        graded_items = []
        correct_cnt = 0
        exposed_kps = []

        for q in exam["questions"]:
            idx_key = str(q["index"])
            sub = answers_map.get(idx_key) or {}
            chosen_key = str(sub.get("chosen_option") or "").strip().upper()
            strokes = int(sub.get("strokes") or 0)
            has_photo = bool(sub.get("has_photo"))
            self.metrics["draft_stroke_total"] += strokes

            is_correct = bool(chosen_key) and (chosen_key == q["correct_option"])
            if is_correct:
                correct_cnt += 1

            # 零草稿盲选监测：答了题但手写草稿板 0 笔且未传草稿图
            no_draft_warn = bool(chosen_key) and (strokes == 0 and not has_photo)
            if no_draft_warn:
                self.error_matrix["步骤书写不规范"] += 1

            kp = self._find_kp(q["kp_id"])
            old_m = kp["mastery"] if kp else 0.50
            new_m, _ = BKTEngine.update_mastery(
                old_m, is_correct, wrong_option_clicks=0, is_exam_mode=True
            )
            if kp:
                kp["mastery"] = new_m
                kp["attempts"] += 1
                kp["last_practiced_days_ago"] = 0

            if not is_correct:
                exposed_kps.append(q["kp_name"])
                if q["type"] == "concept_trap":
                    self.error_matrix["审题漏看隐含条件"] += 1
                elif q["type"] in ("geometry", "word_problem"):
                    self.error_matrix["模型迁移卡壳"] += 1
                else:
                    self.error_matrix["运算与符号粗心"] += 1

                prob_obj = self.all_problems_dict().get(q["problem_id"])
                if prob_obj:
                    self._push_ebbinghaus(
                        prob_obj,
                        f"限时测试《{exam['title']}》误选 {chosen_key or '空白'}",
                        "第 1/3/7 天考后重点复练",
                    )

            chosen_opt_obj = next((o for o in q["options"] if o["key"] == chosen_key), None)
            corr_opt_obj = next((o for o in q["options"] if o["key"] == q["correct_option"]), None)

            graded_items.append(
                {
                    "index": q["index"],
                    "problem_id": q["problem_id"],
                    "title": q["title"],
                    "kp_name": q["kp_name"],
                    "stem": q["stem"],
                    "chosen_key": chosen_key or "未选",
                    "chosen_tex": chosen_opt_obj["tex"] if chosen_opt_obj else "（未作答）",
                    "correct_key": q["correct_option"],
                    "correct_tex": corr_opt_obj["tex"] if corr_opt_obj else q["correct_option"],
                    "strokes": strokes,
                    "no_draft_warn": no_draft_warn,
                    "explanation_tex": q["explanation_tex"],
                    "is_correct": is_correct,
                    "kp_mastery_before": int(round(old_m * 100)),
                    "kp_mastery_after": int(round(new_m * 100)),
                }
            )

        total = len(exam["questions"])
        score = int(round(100 * correct_cnt / max(1, total)))

        report = {
            "exam_id": exam["exam_id"],
            "title": exam["title"],
            "created_at": exam["created_at"],
            "submitted_at": now_str(),
            "score": score,
            "total_count": total,
            "correct_count": correct_cnt,
            "wrong_count": total - correct_cnt,
            "used_sec": used_sec,
            "exposed_kps": list(dict.fromkeys(exposed_kps)),
            "items": graded_items,
        }

        exam["status"] = "graded"
        exam["report"] = report
        self.exam_history.insert(0, report)
        self.exam_history = self.exam_history[:15]
        self.metrics["exams_completed_count"] = len(self.exam_history)
        self.metrics["problems_attempted"] += total
        self.metrics["independent_solve_count"] += correct_cnt

        conn = sqlite3.connect(str(self.db_path))
        conn.execute(
            "INSERT OR REPLACE INTO exam_records_v3 (exam_id, report_json, created_at) VALUES (?, ?, ?)",
            (exam["exam_id"], json.dumps(report, ensure_ascii=False), datetime_str()),
        )
        conn.commit()
        conn.close()

        sev = "success" if score >= 80 else ("warn" if score >= 60 else "danger")
        self.log_event(
            "测评阅卷",
            sev,
            f"测试交卷：《{exam['title']}》得分 {score} 分（{correct_cnt}/{total} 正确，耗时 {used_sec}s）",
            (
                f"暴露待攻坚考点：{', '.join(report['exposed_kps'])}（点击错题可一键进入苏格拉底 ABCD 启发订正）。"
                if report["exposed_kps"]
                else "全部考题独立通关，BKT 知识图谱已点亮绿灯！"
            ),
        )
        return report

    def remediate_exam_question(self, problem_id: str) -> None:
        self.active_exam = None
        if problem_id in self.all_problems_dict():
            prob = self.select_problem(problem_id)
            self.log_event(
                "错题订正",
                "info",
                f"从测试错题进入苏格拉底 ABCD 启发订正：《{prob['title']}》",
                "已从 L1 审题选择题重新引导孩子逐步拆解。",
            )

    def build_parent_briefing(self) -> Dict[str, Any]:
        red_nodes = [n for n in self.knowledge_graph if n["mastery"] < 0.50]
        yellow_nodes = [n for n in self.knowledge_graph if 0.50 <= n["mastery"] < 0.78]
        green_nodes = [n for n in self.knowledge_graph if n["mastery"] >= 0.78]

        prereq_traces = []
        for rn in red_nodes:
            if rn.get("prereq_id"):
                pre = self._find_kp(rn["prereq_id"])
                if pre:
                    prereq_traces.append(
                        {
                            "weak_kp": rn["name"],
                            "weak_mastery": int(rn["mastery"] * 100),
                            "prereq_kp": pre["name"],
                            "prereq_grade": pre["grade"],
                            "action": f"建议先回溯抽查前置节点《{pre['name']}》，再攻克《{rn['name']}》",
                        }
                    )

        top_error = max(self.error_matrix.items(), key=lambda kv: kv[1])
        if self.metrics["draft_stroke_total"] > 5:
            praise = f"“今天做数学题在草稿画板上认真动笔演算了 {self.metrics['draft_stroke_total']} 笔，没有瞎蒙选项，一步一个脚印特别踏实！”"
        elif self.exam_history and self.exam_history[0]["score"] >= 80:
            praise = f"“今天在《{self.exam_history[0]['title']}》限时测试里拿到了 {self.exam_history[0]['score']} 分，独立解题很稳！”"
        else:
            praise = "“今天跟着苏格拉底选择题一步步拆解难点，遇到错项能看懂错因及时纠正，继续保持动笔打草稿的好习惯！”"

        return {
            "focus_minutes": self.metrics["session_focus_minutes"],
            "daily_limit_minutes": self.parent_config["daily_limit_minutes"],
            "independent_rate": int(
                round(
                    100
                    * self.metrics["independent_solve_count"]
                    / max(1, self.metrics["problems_attempted"])
                )
            ),
            "red_count": len(red_nodes),
            "yellow_count": len(yellow_nodes),
            "green_count": len(green_nodes),
            "top_error_dim": top_error[0],
            "top_error_count": top_error[1],
            "prereq_traces": prereq_traces,
            "praise_suggestion": praise,
        }

    def export_full_state(self) -> Dict[str, Any]:
        sess = self.active_session
        prob = self.get_problem(sess["problem_id"])
        active_steps = self._get_active_mcq_steps(prob)
        cur_step = (
            active_steps[sess["step_idx"]]
            if not sess["main_solved"] and sess["step_idx"] < len(active_steps)
            else None
        )

        all_probs = [
            {
                "id": p["id"],
                "title": p["title"],
                "grade_tag": p["grade_tag"],
                "kp_id": p["kp_id"],
                "type": p["type"],
                "stem": p["stem"],
                "is_custom": bool(p.get("is_custom", False)),
            }
            for p in list(CURRICULUM_PROBLEMS.values()) + list(self.custom_problems.values())
        ]

        photo_presets = [
            {
                "key": k,
                "title": v["title"],
                "grade_tag": v["grade_tag"],
                "stem": v["stem"],
            }
            for k, v in PHOTO_WORKSHEET_SAMPLES.items()
        ]

        return {
            "parent_config": self.parent_config,
            "llm_enabled": bool(self.llm_config.get("enabled") and self.llm_config.get("api_key")),
            "llm_model": self.llm_config.get("model", ""),
            "llm_base_url": self.llm_config.get("base_url", ""),
            "photo_presets": photo_presets,
            "problems_catalog": all_probs,
            "current_problem": {
                "id": prob["id"],
                "title": prob["title"],
                "grade_tag": prob["grade_tag"],
                "stem": prob["stem"],
                "type": prob["type"],
                "is_custom": bool(prob.get("is_custom", False)),
                "total_steps": len(active_steps),
                "step_labels": [s["stage"] for s in active_steps],
                "handwriting_samples": prob.get("handwriting_samples", []),
                "explanation_tex": prob.get("explanation_tex", ""),
                "variant": prob["variant"] if sess["variant_unlocked"] else None,
            },
            "session": {
                "problem_id": sess["problem_id"],
                "step_idx": sess["step_idx"],
                "current_step": cur_step,
                "wrong_keys_current_step": sess["wrong_keys_current_step"],
                "last_feedback": sess["last_feedback"],
                "completed_history": sess["completed_history"],
                "total_wrong_clicks": sess["total_wrong_clicks"],
                "draft_strokes": sess["draft_strokes"],
                "last_draft_report": sess["last_draft_report"],
                "main_solved": sess["main_solved"],
                "variant_unlocked": sess["variant_unlocked"],
                "variant_completed": sess["variant_completed"],
                "variant_chosen_key": sess["variant_chosen_key"],
                "variant_passed": sess["variant_passed"],
                "variant_feedback": sess["variant_feedback"],
            },
            "active_exam": self.active_exam,
            "exam_history": self.exam_history,
            "knowledge_graph": self.knowledge_graph,
            "error_matrix": self.error_matrix,
            "ebbinghaus_queue": self.ebbinghaus_queue,
            "metrics": self.metrics,
            "telemetry_logs": self.telemetry_logs,
            "parent_briefing": self.build_parent_briefing(),
        }


STORE = TutorStateStore(DB_PATH)


def render_weekly_target_paper_html(store: TutorStateStore) -> str:
    today = datetime.date.today().strftime("%Y-%m-%d")
    brief = store.build_parent_briefing()
    weak_nodes = sorted(store.knowledge_graph, key=lambda x: x["mastery"])[:3]
    weak_badges = "、".join([f"{n['name']}（掌握度 {int(n['mastery']*100)}%）" for n in weak_nodes])

    questions_html = ""
    items = []
    for pid, p in store.all_problems_dict().items():
        v = p["variant"]
        opts_html = "".join(
            [f'<span style="margin-right:24px;"><strong>{o["key"]}.</strong> {o["tex"]}</span>' for o in v["options"]]
        )
        items.append(
            {
                "kp_name": p["grade_tag"],
                "reason": "薄弱考点同源变式抽查",
                "stem": v["stem"].replace("【当场变式验真】", "").replace("【当场变式验真 · 无提示独立点选】", ""),
                "opts_html": opts_html,
                "answer": v["correct_option"],
            }
        )
        if len(items) >= 4:
            break

    ans_list = []
    for idx, item in enumerate(items, start=1):
        ans_list.append(f"第 {idx} 题：{item['answer']}")
        questions_html += f"""
        <div class="q-box">
            <div class="q-meta">
                <span class="q-num">第 {idx} 题</span>
                <span class="q-kp">靶向考点：{item['kp_name']}</span>
            </div>
            <div class="q-stem">{item['stem']}</div>
            <div style="margin: 8px 0 12px; font-size: 14.5px;">{item['opts_html']}</div>
            <div class="draft-area">【手写演算草稿区（请写出演算步骤并圈出选项，做完后拍照上传自动核销）】</div>
        </div>
        """

    return f"""<!DOCTYPE html>
<html lang="zh-CN">
<head>
<meta charset="UTF-8">
<title>周末 15 分钟数学靶向清零卷 - {today}</title>
<link rel="stylesheet" href="https://cdn.jsdelivr.net/npm/katex@0.16.11/dist/katex.min.css">
<script defer src="https://cdn.jsdelivr.net/npm/katex@0.16.11/dist/katex.min.js"></script>
<script defer src="https://cdn.jsdelivr.net/npm/katex@0.16.11/dist/contrib/auto-render.min.js"
  onload="renderMathInElement(document.body, {{delimiters:[{{left:'$$',right:'$$',display:true}},{{left:'$',right:'$',display:false}}]}});"></script>
<style>
  body {{ font-family: -apple-system, "PingFang SC", "Microsoft YaHei", sans-serif; color: #1e293b; max-width: 820px; margin: 24px auto; padding: 0 20px; }}
  .toolbar {{ display: flex; justify-content: space-between; align-items: center; background: #eff6ff; border: 1px solid #bfdbfe; padding: 12px 18px; border-radius: 10px; margin-bottom: 24px; }}
  .btn-print {{ background: #2563eb; color: #fff; border: none; padding: 8px 18px; border-radius: 6px; font-size: 14px; font-weight: 600; cursor: pointer; }}
  .header {{ text-align: center; border-bottom: 2px solid #0f172a; padding-bottom: 14px; margin-bottom: 18px; }}
  .header h1 {{ margin: 0 0 8px 0; font-size: 22px; }}
  .sub {{ font-size: 13px; color: #475569; }}
  .diag-banner {{ background: #f8fafc; border: 1px dashed #94a3b8; padding: 12px 16px; border-radius: 8px; font-size: 13px; margin-bottom: 20px; line-height: 1.6; }}
  .q-box {{ margin-bottom: 22px; page-break-inside: avoid; }}
  .q-meta {{ font-size: 12px; color: #475569; margin-bottom: 6px; display: flex; gap: 12px; }}
  .q-num {{ font-weight: 700; color: #0f172a; background: #e2e8f0; padding: 2px 8px; border-radius: 4px; }}
  .q-kp {{ color: #1d4ed8; font-weight: 600; }}
  .q-stem {{ font-size: 15.5px; font-weight: 600; margin: 8px 0; line-height: 1.7; }}
  .draft-area {{ height: 105px; border: 1px solid #cbd5e1; border-radius: 6px; padding: 8px 12px; font-size: 12px; color: #94a3b8; }}
  .footer-ans {{ margin-top: 32px; padding-top: 12px; border-top: 1px dashed #cbd5e1; font-size: 12px; color: #64748b; transform: rotate(180deg); text-align: right; }}
  @media print {{ .toolbar {{ display: none; }} body {{ margin: 0; }} }}
</style>
</head>
<body>
  <div class="toolbar">
    <div>🖨️ <strong>零废题 TeX 靶向组卷已完成</strong>（选择题 + 手写演算区，做完拍照即可自动批改核销）。</div>
    <button class="btn-print" onclick="window.print()">一键打印 / 导出 PDF</button>
  </div>
  <div class="header">
    <h1>「数智伴学」周末 15 分钟数学靶向清零卷</h1>
    <div class="sub">生成日期：{today} ｜ 护栏学段：{store.parent_config['grade_guardrail']} ｜ 建议限时：15 分钟 ｜ 姓名：__________</div>
  </div>
  <div class="diag-banner">
    <strong>📊 本周 AI 学情靶向诊断摘要：</strong><br/>
    • <strong>重点攻坚薄弱节点</strong>：{weak_badges}<br/>
    • <strong>高频错因提醒</strong>：近期首要错因为【{brief['top_error_dim']}】，请务必在演算区动笔写出变形过程再选 ABCD！
  </div>
  {questions_html}
  <div class="footer-ans">
    【家长核对倒置参考答案】{" ｜ ".join(ans_list)}
  </div>
</body>
</html>"""


class TutorRequestHandler(BaseHTTPRequestHandler):
    def log_message(self, fmt: str, *args: Any) -> None:
        return

    def _send_json(self, data: Any, status: int = 200) -> None:
        raw = json.dumps(data, ensure_ascii=False).encode("utf-8")
        self.send_response(status)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(raw)))
        self.send_header("Cache-Control", "no-store")
        self.end_headers()
        self.wfile.write(raw)

    def _send_html(self, html: str, status: int = 200) -> None:
        raw = html.encode("utf-8")
        self.send_response(status)
        self.send_header("Content-Type", "text/html; charset=utf-8")
        self.send_header("Content-Length", str(len(raw)))
        self.end_headers()
        self.wfile.write(raw)

    def _serve_static(self, rel_path: str) -> None:
        target = (STATIC_DIR / rel_path).resolve()
        if not str(target).startswith(str(STATIC_DIR)) or not target.is_file():
            self.send_error(404, "Not Found")
            return
        ext = target.suffix.lower()
        ctype = {
            ".html": "text/html; charset=utf-8",
            ".css": "text/css; charset=utf-8",
            ".js": "application/javascript; charset=utf-8",
            ".svg": "image/svg+xml",
        }.get(ext, "application/octet-stream")
        raw = target.read_bytes()
        self.send_response(200)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(len(raw)))
        self.send_header("Cache-Control", "no-store")
        self.end_headers()
        self.wfile.write(raw)

    def _read_json_body(self) -> Dict[str, Any]:
        length = int(self.headers.get("Content-Length", "0"))
        if length <= 0:
            return {}
        return json.loads(self.rfile.read(length).decode("utf-8"))

    def do_GET(self) -> None:
        parsed = urlparse(self.path)
        path = parsed.path

        if path == "/" or path == "/index.html":
            self._serve_static("index.html")
        elif path.startswith("/static/"):
            self._serve_static(path[len("/static/") :])
        elif path.lstrip("/") in ("styles.css", "app.js", "standalone_engine.js", "manifest.json", "icon.svg"):
            self._serve_static(path.lstrip("/"))
        elif path == "/api/state":
            self._send_json(STORE.export_full_state())
        elif path == "/api/parent/weekly_paper":
            self._send_html(render_weekly_target_paper_html(STORE))
        else:
            self.send_error(404, "Not Found")

    def do_POST(self) -> None:
        parsed = urlparse(self.path)
        path = parsed.path
        try:
            body = self._read_json_body()
        except Exception as e:
            self._send_json({"ok": False, "error": f"JSON 解析错误: {e}"}, 400)
            return

        if path == "/api/problem/select":
            pid = body.get("problem_id", "p1")
            if pid not in STORE.all_problems_dict():
                self._send_json({"ok": False, "error": "未找到该题目"}, 404)
                return
            STORE.select_problem(pid)
            self._send_json({"ok": True, "state": STORE.export_full_state()})

        elif path == "/api/tutor/choose_option":
            res = STORE.choose_socratic_option(
                body.get("option_key", ""),
                body.get("step_elapsed_sec"),
                int(body.get("draft_strokes") or 0),
            )
            self._send_json({"ok": True, "result": res, "state": STORE.export_full_state()})

        elif path == "/api/tutor/choose_variant":
            res = STORE.choose_variant_option(
                body.get("option_key", ""),
                int(body.get("draft_strokes") or 0),
            )
            self._send_json({"ok": True, "result": res, "state": STORE.export_full_state()})

        elif path == "/api/vision/recognize_draft":
            res = STORE.recognize_handwriting_draft(body)
            self._send_json({"ok": True, "result": res, "state": STORE.export_full_state()})

        elif path == "/api/vision/recognize_problem":
            try:
                res = STORE.recognize_problem_photo(body)
                self._send_json({"ok": True, "result": res, "state": STORE.export_full_state()})
            except ValueError as e:
                self._send_json({"ok": False, "error": str(e)}, 400)

        elif path == "/api/problem/delete":
            STORE.delete_custom_problem(body.get("problem_id", ""))
            self._send_json({"ok": True, "state": STORE.export_full_state()})

        elif path == "/api/exam/assign":
            try:
                exam = STORE.assign_exam(body)
                self._send_json({"ok": True, "exam": exam, "state": STORE.export_full_state()})
            except ValueError as e:
                self._send_json({"ok": False, "error": str(e)}, 400)

        elif path == "/api/exam/submit":
            try:
                rep = STORE.submit_exam(body.get("answers") or {}, body.get("elapsed_sec"))
                self._send_json({"ok": True, "report": rep, "state": STORE.export_full_state()})
            except ValueError as e:
                self._send_json({"ok": False, "error": str(e)}, 400)

        elif path == "/api/exam/remediate":
            STORE.remediate_exam_question(body.get("problem_id", "p1"))
            self._send_json({"ok": True, "state": STORE.export_full_state()})

        elif path == "/api/exam/exit":
            STORE.active_exam = None
            STORE.log_event("测评结束", "info", "已退出测评视图返回苏格拉底 ABCD 伴学态", "可针对错题继续分步点选练习。")
            self._send_json({"ok": True, "state": STORE.export_full_state()})

        elif path == "/api/parent/config":
            cfg = STORE.parent_config
            for key in ("grade_guardrail", "tutor_mode", "anti_rush_seconds", "daily_limit_minutes"):
                if key in body:
                    cfg[key] = body[key]
            # 若正在做鸡兔同笼且切换了小/初护栏，重置该题步骤以立即刷新对应的 ABCD 选项树
            if STORE.active_session.get("problem_id") == "p2" and "grade_guardrail" in body:
                STORE.select_problem("p2")
            STORE.log_event(
                "家长管控",
                "info",
                "家长端更新了伴学管控规则",
                f"当前护栏：{cfg['grade_guardrail']} ｜ 防盲猜秒选冷却：{cfg['anti_rush_seconds']}s",
            )
            self._send_json({"ok": True, "state": STORE.export_full_state()})

        elif path == "/api/parent/verify_ebbinghaus":
            eb_id = body.get("id")
            for item in STORE.ebbinghaus_queue:
                if item["id"] == eb_id:
                    item["status"] = "已拍照核销绿灯"
                    STORE.log_event(
                        "复练销账",
                        "success",
                        f"完成纸质拍照核销：{item['title']}",
                        f"靶向考点【{item['kp_name']}】已完成复练销账！",
                    )
                    break
            self._send_json({"ok": True, "state": STORE.export_full_state()})

        elif path == "/api/settings/llm":
            for k in ("enabled", "base_url", "api_key", "model"):
                if k in body:
                    STORE.llm_config[k] = str(body[k]).strip()
            STORE.log_event(
                "视觉大模型配置",
                "info",
                "已更新多模态大模型 API 配置",
                f"当前状态：{'已启用 ' + STORE.llm_config['model'] + ' 实拍视觉 OCR' if STORE.llm_config.get('enabled') else '使用内置离线视觉样张与符号引擎'}",
            )
            self._send_json({"ok": True, "state": STORE.export_full_state()})

        elif path == "/api/demo/reset":
            STORE.reset_to_demo_seed(keep_llm=True, keep_custom=True)
            self._send_json({"ok": True, "state": STORE.export_full_state()})

        else:
            self._send_json({"ok": False, "error": "未知接口"}, 404)


class ReusableThreadingHTTPServer(ThreadingHTTPServer):
    allow_reuse_address = True


def run_server(host: str = "127.0.0.1", port: int = 8765) -> None:
    STATIC_DIR.mkdir(parents=True, exist_ok=True)
    server = None
    chosen_port = port
    for candidate in range(port, port + 10):
        try:
            server = ReusableThreadingHTTPServer((host, candidate), TutorRequestHandler)
            chosen_port = candidate
            break
        except OSError as e:
            if e.errno == 48 and candidate < port + 9:
                continue
            raise
    if chosen_port != port:
        print(f"⚠️ 端口 {port} 已被占用，已自动切换至空闲端口 {chosen_port}")
    print(f"🚀 「数智伴学」MVP 本地服务已启动: http://{host}:{chosen_port}")
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        print("\n服务已停止。")
        server.server_close()


if __name__ == "__main__":
    port = int(os.environ.get("PORT", "8765"))
    run_server("127.0.0.1", port)
