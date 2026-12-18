#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
核心数学符号验算引擎、全流程 A/B/C/D 苏格拉底诊断式选择题树、视觉拍题模板库与 BKT 学情追踪算法
零第三方依赖（基于 Python 标准库 ast + fractions + re）
"""

import ast
import re
from fractions import Fraction
from typing import Any, Dict, List, Optional, Tuple


class Poly:
    """精确有理数系数一元多项式"""

    def __init__(self, coeffs: Optional[Dict[int, Fraction]] = None):
        self.coeffs: Dict[int, Fraction] = {}
        if coeffs:
            for deg, val in coeffs.items():
                fval = Fraction(val)
                if fval != 0:
                    self.coeffs[int(deg)] = fval

    def degree(self) -> int:
        return max(self.coeffs.keys()) if self.coeffs else 0

    def coeff(self, deg: int) -> Fraction:
        return self.coeffs.get(deg, Fraction(0))

    def is_zero(self) -> bool:
        return len(self.coeffs) == 0

    def is_constant(self) -> bool:
        return all(d == 0 for d in self.coeffs.keys())

    def __add__(self, other: "Poly") -> "Poly":
        res = dict(self.coeffs)
        for d, v in other.coeffs.items():
            res[d] = res.get(d, Fraction(0)) + v
        return Poly(res)

    def __sub__(self, other: "Poly") -> "Poly":
        res = dict(self.coeffs)
        for d, v in other.coeffs.items():
            res[d] = res.get(d, Fraction(0)) - v
        return Poly(res)

    def __neg__(self) -> "Poly":
        return Poly({d: -v for d, v in self.coeffs.items()})

    def __mul__(self, other: "Poly") -> "Poly":
        res: Dict[int, Fraction] = {}
        for d1, v1 in self.coeffs.items():
            for d2, v2 in other.coeffs.items():
                if d1 + d2 > 4:
                    raise ValueError("暂支持最高四次代数式验算")
                res[d1 + d2] = res.get(d1 + d2, Fraction(0)) + v1 * v2
        return Poly(res)

    def __truediv__(self, other: "Poly") -> "Poly":
        if not other.is_constant() or other.is_zero():
            raise ValueError("除数必须为非零常数")
        c = other.coeff(0)
        return Poly({d: v / c for d, v in self.coeffs.items()})

    def __pow__(self, power: int) -> "Poly":
        if not isinstance(power, int) or power < 0 or power > 3:
            raise ValueError("幂次需为 0~3 的整数")
        res = Poly({0: Fraction(1)})
        for _ in range(power):
            res = res * self
        return res


def plain_math_to_tex(expr: str) -> str:
    """将常见算式智能转换为标准 LaTeX 公式"""
    s = expr.strip()
    s = re.sub(r"\(([^()]+)\)\s*/\s*\(([^()]+)\)", r"\\frac{\1}{\2}", s)
    s = re.sub(r"\(([^()]+)\)\s*/\s*([a-zA-Z0-9]+)", r"\\frac{\1}{\2}", s)
    s = re.sub(r"([a-zA-Z0-9]+)\s*/\s*\(([^()]+)\)", r"\\frac{\1}{\2}", s)
    s = re.sub(r"\b(\d+[a-zA-Z]?)\s*/\s*(\d+)\b", r"\\frac{\1}{\2}", s)
    s = re.sub(r"\^\(([^()]+)\)", r"^{\1}", s)
    s = re.sub(r"\^([0-9a-zA-Z+-]+)", r"^{\1}", s)
    s = s.replace("²", "^{2}").replace("³", "^{3}")
    s = s.replace("△", "\\triangle ").replace("!=", "\\neq ").replace("≠", "\\neq ")
    s = s.replace("<=", "\\le ").replace("≤", "\\le ").replace(">=", "\\ge ").replace("≥", "\\ge ")
    s = s.replace("±", "\\pm ").replace("×", "\\times ").replace("÷", "\\div ")
    s = re.sub(r"(\d)\*([a-zA-Z(])", r"\1\2", s)
    return s


def format_fraction(f: Fraction) -> str:
    if f.denominator == 1:
        return str(f.numerator)
    return f"{f.numerator}/{f.denominator}"


def format_fraction_tex(f: Fraction) -> str:
    if f.denominator == 1:
        return str(f.numerator)
    if f < 0:
        return f"-\\frac{{{abs(f.numerator)}}}{{{f.denominator}}}"
    return f"\\frac{{{f.numerator}}}{{{f.denominator}}}"


class SymbolicStepVerifier:
    """安全 AST 代数方程解析与草稿图片 OCR 后的逐行等价性/错因诊断器"""

    @staticmethod
    def normalize_expr(text: str) -> str:
        s = text.strip().strip("$")
        while "\\frac" in s:
            new_s = re.sub(r"\\frac\{([^{}]+)\}\{([^{}]+)\}", r"((\1)/(\2))", s)
            if new_s == s:
                break
            s = new_s
        s = re.sub(r"\^\{([^{}]+)\}", r"**(\1)", s)
        replacements = {
            "\\times": "*",
            "\\cdot": "*",
            "\\div": "/",
            "\\left(": "(",
            "\\right)": ")",
            "（": "(",
            "）": ")",
            "＝": "=",
            "＋": "+",
            "－": "-",
            "—": "-",
            "–": "-",
            "×": "*",
            "·": "*",
            "÷": "/",
            "X": "x",
            "ｘ": "x",
            "²": "**2",
            "^2": "**2",
            " ": "",
        }
        for k, v in replacements.items():
            s = s.replace(k, v)
        s = re.sub(r"^(解[:：]?|第?\d+[步.、:：)]\s*|[①②③④⑤⑥]\s*)", "", s)
        s = re.sub(r"(\d)(x)", r"\1*\2", s)
        s = re.sub(r"(\d)\(", r"\1*(", s)
        s = re.sub(r"\)(x|\d|\()", r")*\1", s)
        s = re.sub(r"(x)\(", r"\1*(", s)
        return s

    @classmethod
    def _eval_ast(cls, node: ast.AST) -> Poly:
        if isinstance(node, ast.Expression):
            return cls._eval_ast(node.body)
        if isinstance(node, ast.Constant) and isinstance(node.value, (int, float)):
            return Poly({0: Fraction(str(node.value))})
        if isinstance(node, ast.Num):
            return Poly({0: Fraction(str(node.n))})
        if isinstance(node, ast.Name):
            if node.id == "x":
                return Poly({1: Fraction(1)})
            raise ValueError(f"包含未识别的变量 '{node.id}'")
        if isinstance(node, ast.UnaryOp):
            operand = cls._eval_ast(node.operand)
            if isinstance(node.op, ast.UAdd):
                return operand
            if isinstance(node.op, ast.USub):
                return -operand
        if isinstance(node, ast.BinOp):
            left = cls._eval_ast(node.left)
            right = cls._eval_ast(node.right)
            if isinstance(node.op, ast.Add):
                return left + right
            if isinstance(node.op, ast.Sub):
                return left - right
            if isinstance(node.op, ast.Mult):
                return left * right
            if isinstance(node.op, ast.Div):
                return left / right
            if isinstance(node.op, ast.Pow):
                if not right.is_constant():
                    raise ValueError("指数必须为常数")
                exp_val = right.coeff(0)
                if exp_val.denominator != 1:
                    raise ValueError("指数必须为整数")
                return left ** int(exp_val.numerator)
        raise ValueError("不支持的数学表达式结构")

    @classmethod
    def parse_equation(cls, raw_eq: str) -> Dict[str, Any]:
        norm = cls.normalize_expr(raw_eq)
        if "=" not in norm:
            raise ValueError("缺少等号 '='")
        parts = norm.split("=")
        if len(parts) != 2 or not parts[0] or not parts[1]:
            raise ValueError("等式结构不完整")
        lhs_poly = cls._eval_ast(ast.parse(parts[0], mode="eval"))
        rhs_poly = cls._eval_ast(ast.parse(parts[1], mode="eval"))
        diff = lhs_poly - rhs_poly
        deg = diff.degree()

        root: Optional[Fraction] = None
        if deg == 1 and diff.coeff(1) != 0:
            root = -diff.coeff(0) / diff.coeff(1)

        return {
            "raw": raw_eq.strip(),
            "tex": plain_math_to_tex(raw_eq.strip()),
            "normalized": norm,
            "lhs": lhs_poly,
            "rhs": rhs_poly,
            "diff": diff,
            "degree": deg,
            "root": root,
            "is_solved_form": (
                (parts[0] == "x" and rhs_poly.is_constant())
                or (parts[1] == "x" and lhs_poly.is_constant())
            ),
        }

    @staticmethod
    def are_equivalent(eq1: Dict[str, Any], eq2: Dict[str, Any]) -> bool:
        d1: Poly = eq1["diff"]
        d2: Poly = eq2["diff"]
        if d1.is_zero() and d2.is_zero():
            return True
        if d1.is_zero() != d2.is_zero():
            return False
        if d1.degree() != d2.degree():
            return False
        top = d1.degree()
        ratio = d2.coeff(top) / d1.coeff(top)
        if ratio == 0:
            return False
        for deg in range(top + 1):
            if d2.coeff(deg) != d1.coeff(deg) * ratio:
                return False
        return True

    @classmethod
    def diagnose_step_transition(
        cls, prev_eq: Dict[str, Any], curr_eq: Dict[str, Any], line_no: int
    ) -> Dict[str, str]:
        p_lhs, p_rhs = prev_eq["lhs"], prev_eq["rhs"]
        c_lhs, c_rhs = curr_eq["lhs"], curr_eq["rhs"]
        p_diff, c_diff = prev_eq["diff"], curr_eq["diff"]
        curr_tex = curr_eq["tex"]

        prev_has_frac = any(
            v.denominator != 1 for v in list(p_lhs.coeffs.values()) + list(p_rhs.coeffs.values())
        )
        curr_all_int = all(
            v.denominator == 1 for v in list(c_lhs.coeffs.values()) + list(c_rhs.coeffs.values())
        )
        if prev_has_frac and curr_all_int and p_diff.coeff(1) != 0:
            scale = c_diff.coeff(1) / p_diff.coeff(1)
            if scale > 1 and c_diff.coeff(0) != p_diff.coeff(0) * scale:
                return {
                    "error_type": "去分母漏乘不含分母的独立常数项",
                    "dimension": "步骤书写不规范",
                    "socratic_feedback": (
                        f"📸 **手写草稿识图排雷**：识别到你手写草稿的**第 {line_no} 行**为 ${curr_tex}$。"
                        f"去分母时每一项都要乘公倍数，看看那个**没有分母的常数项**是不是漏乘了？"
                    ),
                }

        delta_x = c_diff.coeff(1) - p_diff.coeff(1)
        delta_c = c_diff.coeff(0) - p_diff.coeff(0)
        if delta_x != 0 and delta_c == 0 and (
            delta_x == 2 * p_rhs.coeff(1) or delta_x == -2 * p_lhs.coeff(1)
        ):
            return {
                "error_type": "移项忘变号（未知数项）",
                "dimension": "运算与符号粗心",
                "socratic_feedback": (
                    f"📸 **手写草稿识图排雷**：识别到**第 {line_no} 行** ${curr_tex}$ 中，"
                    f"含 $x$ 的项跨过等号移项时**忘记变号**啦！请在草稿画板上修正符号。"
                ),
            }
        if delta_c != 0 and delta_x == 0 and (
            delta_c == 2 * p_lhs.coeff(0) or delta_c == -2 * p_rhs.coeff(0)
        ):
            return {
                "error_type": "移项忘变号（常数项）",
                "dimension": "运算与符号粗心",
                "socratic_feedback": (
                    f"📸 **手写草稿识图排雷**：识别到**第 {line_no} 行** ${curr_tex}$ 中，"
                    f"常数项跨过等号移项时没有变号哦！"
                ),
            }

        if "(" in prev_eq["raw"] and "(" not in curr_eq["raw"]:
            return {
                "error_type": "去括号漏乘或括号前负号未变号",
                "dimension": "概念公式遗忘",
                "socratic_feedback": (
                    f"📸 **手写草稿识图排雷**：识别到**第 {line_no} 行** ${curr_tex}$ 去括号有误！"
                    f"请检查括号外的系数是否乘到了括号内的每一项。"
                ),
            }

        return {
            "error_type": "合并同类项或算术计算失误",
            "dimension": "运算与符号粗心",
            "socratic_feedback": (
                f"📸 **手写草稿识图排雷**：识别到**第 {line_no} 行** ${curr_tex}$ 与上一步不等价，请复查该行的系数加减。"
            ),
        }

    @classmethod
    def verify_draft_lines(cls, ref_equation: str, draft_text: str) -> Dict[str, Any]:
        ref = cls.parse_equation(ref_equation)
        lines = [ln.strip() for ln in draft_text.splitlines() if ln.strip()]
        if not lines:
            return {
                "ok": False,
                "status": "empty",
                "message": "草稿画板尚未识别到算式笔迹，请先在画板书写或选择一张手写草稿照片！",
            }

        step_reports = []
        prev = ref
        for idx, line in enumerate(lines, start=1):
            try:
                parsed = cls.parse_equation(line)
            except ValueError as e:
                return {
                    "ok": False,
                    "status": "syntax_error",
                    "error_line": idx,
                    "dimension": "步骤书写不规范",
                    "step_reports": step_reports,
                    "message": f"识别到的第 {idx} 行 `{line}` 不是完整等式（{str(e)}）。",
                }

            if cls.are_equivalent(prev, parsed):
                step_reports.append(
                    {"line": idx, "raw": line, "tex": parsed["tex"], "valid": True}
                )
                prev = parsed
            else:
                diag = cls.diagnose_step_transition(prev, parsed, idx)
                step_reports.append(
                    {
                        "line": idx,
                        "raw": line,
                        "tex": parsed["tex"],
                        "valid": False,
                        "error_type": diag["error_type"],
                    }
                )
                return {
                    "ok": False,
                    "status": "step_error",
                    "error_line": idx,
                    "error_type": diag["error_type"],
                    "dimension": diag["dimension"],
                    "step_reports": step_reports,
                    "message": diag["socratic_feedback"],
                }

        last_parsed = cls.parse_equation(lines[-1])
        return {
            "ok": True,
            "status": "solved_cleanly" if last_parsed["is_solved_form"] else "partial_correct",
            "step_reports": step_reports,
            "message": (
                f"✅ **手写草稿识图验算全对**：共识别出 {len(lines)} 步手写推导（末行 ${last_parsed['tex']}$），每一步均严谨等价！"
            ),
        }


# ==================== 标准教材知识图谱 ====================

INITIAL_KNOWLEDGE_GRAPH: List[Dict[str, Any]] = [
    {
        "kp_id": "arith_assumption",
        "name": "算术假设法与抬腿模型",
        "grade": "小学五年级",
        "chapter": "数学广角·鸡兔同笼",
        "prereq_id": None,
        "mastery": 0.78,
        "attempts": 5,
        "last_practiced_days_ago": 2,
    },
    {
        "kp_id": "alg_int_ops",
        "name": "整式加减与去括号变号法则",
        "grade": "初中七年级",
        "chapter": "第二章·整式的加减",
        "prereq_id": None,
        "mastery": 0.84,
        "attempts": 9,
        "last_practiced_days_ago": 3,
    },
    {
        "kp_id": "alg_linear_eq_denom",
        "name": "一元一次方程·去分母与移项",
        "grade": "初中七年级",
        "chapter": "第三章·一元一次方程",
        "prereq_id": "alg_int_ops",
        "mastery": 0.52,
        "attempts": 6,
        "last_practiced_days_ago": 1,
    },
    {
        "kp_id": "alg_word_modeling",
        "name": "一元一次方程实际应用建模",
        "grade": "初中七年级",
        "chapter": "第三章·实际问题与方程",
        "prereq_id": "alg_linear_eq_denom",
        "mastery": 0.68,
        "attempts": 4,
        "last_practiced_days_ago": 5,
    },
    {
        "kp_id": "alg_param_linear",
        "name": "含参方程与分式隐含限制条件",
        "grade": "初中七年级",
        "chapter": "第三章·含参专题压轴",
        "prereq_id": "alg_linear_eq_denom",
        "mastery": 0.36,
        "attempts": 3,
        "last_practiced_days_ago": 8,
    },
    {
        "kp_id": "geo_triangle_ineq",
        "name": "三角形三边关系与勾股定理",
        "grade": "初中八年级",
        "chapter": "第十一章·三角形",
        "prereq_id": None,
        "mastery": 0.81,
        "attempts": 7,
        "last_practiced_days_ago": 4,
    },
    {
        "kp_id": "geo_median_auxiliary",
        "name": "全等三角形·倍长中线与折叠模型",
        "grade": "初中八年级",
        "chapter": "第十二章·全等三角形",
        "prereq_id": "geo_triangle_ineq",
        "mastery": 0.41,
        "attempts": 4,
        "last_practiced_days_ago": 1,
    },
]


# ==================== 全流程 A/B/C/D 苏格拉底选择题母题库 ====================
# 学生全程无需打字输入任何公式，每一步均通过点选 A / B / C / D 推进，每个错误干扰项均映射具体错因！

CURRICULUM_PROBLEMS: Dict[str, Dict[str, Any]] = {
    "p1": {
        "id": "p1",
        "title": "高频易错：含分母一元一次方程求解",
        "grade_tag": "初中七年级 · 人教版第三章",
        "kp_id": "alg_linear_eq_denom",
        "type": "equation",
        "symbolic_eq": "(2*x - 1)/3 - 1 = (x + 2)/2",
        "stem": "解方程：$$\\frac{2x - 1}{3} - 1 = \\frac{x + 2}{2}$$",
        "answer": "14",
        "accepted_answers": ["14", "C"],
        "final_options": [
            {"key": "A", "tex": "$x = 10$"},
            {"key": "B", "tex": "$x = 9$"},
            {"key": "C", "tex": "$x = 14$"},
            {"key": "D", "tex": "$x = -2$"},
        ],
        "correct_option": "C",
        "explanation_tex": "两边同乘 $6$（三项都要乘）得 $2(2x-1) - 6 = 3(x+2)$，去括号得 $4x - 2 - 6 = 3x + 6$，移项合并得 $x = 14$。",
        "handwriting_samples": [
            {
                "id": "hw_p1_err1",
                "label": "📸 拍手写草稿样张1：去分母漏乘 -1",
                "ink_lines": ["2(2x - 1) - 1 = 3(x + 2)", "4x - 2 - 1 = 3x + 6", "x = 9"],
            },
            {
                "id": "hw_p1_err2",
                "label": "📸 拍手写草稿样张2：移项忘变号",
                "ink_lines": ["2(2x - 1) - 6 = 3(x + 2)", "4x - 8 = 3x + 6", "4x + 3x = 6 + 8"],
            },
            {
                "id": "hw_p1_ok",
                "label": "📸 拍手写草稿样张3：标准满分步骤",
                "ink_lines": ["2(2x - 1) - 6 = 3(x + 2)", "4x - 8 = 3x + 6", "x = 14"],
            },
        ],
        "mcq_steps": [
            {
                "level": 1,
                "stage": "L1 审题锚定",
                "prompt_tex": "观察方程 $\\frac{2x - 1}{3} - 1 = \\frac{x + 2}{2}$，为了一次性去掉分母 $3$ 和 $2$，下列去分母方案正确的是哪一项？",
                "options": [
                    {
                        "key": "A",
                        "tex": "两边同乘 $6$，只有左右两个分数（共 $2$ 项）需要乘 $6$",
                        "is_correct": False,
                        "error_dim": "步骤书写不规范",
                        "feedback_tex": "❌ 掉进头号易错陷阱啦！中间孤零零的常数 $-1$ 也是等式左边的一项，如果它不乘 $6$，等式左右还相等吗？再选一次！",
                    },
                    {
                        "key": "B",
                        "tex": "两边同乘 $6$，包括独立常数 $-1$ 在内总共 $3$ 项都要乘 $6$",
                        "is_correct": True,
                        "feedback_tex": "✅ 审题非常严密！左右共 $3$ 项，每一项都不能漏乘最小公倍数 $6$。",
                    },
                    {
                        "key": "C",
                        "tex": "两边同乘 $5$（因为 $3 + 2 = 5$），总共 $3$ 项都要乘",
                        "is_correct": False,
                        "error_dim": "概念公式遗忘",
                        "feedback_tex": "❌ 最小公倍数不是把分母相加哦！能同时被 $3$ 和 $2$ 整除的最小正整数是几？",
                    },
                    {
                        "key": "D",
                        "tex": "直接把分母划掉，写成 $(2x - 1) - 1 = x + 2$",
                        "is_correct": False,
                        "error_dim": "概念公式遗忘",
                        "feedback_tex": "❌ 分数线代表除法，不能直接擦掉分母！必须两边同乘最小公倍数约分。",
                    },
                ],
            },
            {
                "level": 2,
                "stage": "L2 概念唤醒（去分母加括号）",
                "prompt_tex": "把方程每一项都乘以 $6$ 并约分后，哪一步写法是**完全规范**的？",
                "options": [
                    {
                        "key": "A",
                        "tex": "$2(2x - 1) - 1 = 3(x + 2)$",
                        "is_correct": False,
                        "error_dim": "步骤书写不规范",
                        "feedback_tex": "❌ 你看中间的 $-1$ 还是没乘 $6$ 哦！$-1 \\times 6$ 应该变成多少？",
                    },
                    {
                        "key": "B",
                        "tex": "$4x - 1 - 6 = 3x + 2$",
                        "is_correct": False,
                        "error_dim": "概念公式遗忘",
                        "feedback_tex": "❌ 分数线自带“隐形括号”！分子 $2x - 1$ 是整体，乘 $2$ 时后面的 $-1$ 也要乘 $2$，必须先套上括号！",
                    },
                    {
                        "key": "C",
                        "tex": "$2(2x - 1) - 6 = 3(x + 2)$",
                        "is_correct": True,
                        "feedback_tex": "✅ 太稳了！既给分子多项式套上了括号，也没有漏乘中间的 $-6$！",
                    },
                    {
                        "key": "D",
                        "tex": "$3(2x - 1) - 6 = 2(x + 2)$",
                        "is_correct": False,
                        "error_dim": "运算与符号粗心",
                        "feedback_tex": "❌ 约分乘反啦！左边分母是 $3$，$6 \\div 3 = 2$，所以左边括号外应该是 $2$ 而不是 $3$。",
                    },
                ],
            },
            {
                "level": 3,
                "stage": "L3 步骤拆解（去括号合并）",
                "prompt_tex": "将 $2(2x - 1) - 6 = 3(x + 2)$ 展开括号并合并左边常数项，结果应为？",
                "options": [
                    {
                        "key": "A",
                        "tex": "$4x - 8 = 3x + 6$",
                        "is_correct": True,
                        "feedback_tex": "✅ 精准！$4x - 2 - 6 = 4x - 8$，右边 $3x + 6$，一步不差！",
                    },
                    {
                        "key": "B",
                        "tex": "$4x + 2 - 6 = 3x + 6$（即 $4x - 4 = 3x + 6$）",
                        "is_correct": False,
                        "error_dim": "运算与符号粗心",
                        "feedback_tex": "❌ 注意括号里是减号：$2 \\times (-1) = -2$，不是 $+2$ 哦！",
                    },
                    {
                        "key": "C",
                        "tex": "$4x - 2 - 6 = 3x + 2$",
                        "is_correct": False,
                        "error_dim": "概念公式遗忘",
                        "feedback_tex": "❌ 等号右边 $3(x + 2)$ 用乘法分配律展开时，$3$ 也要乘后面的 $+2$！",
                    },
                    {
                        "key": "D",
                        "tex": "$2x - 8 = 3x + 6$",
                        "is_correct": False,
                        "error_dim": "运算与符号粗心",
                        "feedback_tex": "❌ 左边 $2 \\times 2x$ 应该是 $4x$ 哦！",
                    },
                ],
            },
            {
                "level": 4,
                "stage": "L4 移项变号与终局求解",
                "prompt_tex": "最后一步：对 $4x - 8 = 3x + 6$ 移项求解，正确的移项与最终得数是？",
                "options": [
                    {
                        "key": "A",
                        "tex": "$4x + 3x = 6 + 8 \\Rightarrow x = 2$",
                        "is_correct": False,
                        "error_dim": "运算与符号粗心",
                        "feedback_tex": "❌ 右边的 $+3x$ 跨过等号移到左边，正号必须变成**负号**（$-3x$）！",
                    },
                    {
                        "key": "B",
                        "tex": "$4x - 3x = 6 - 8 \\Rightarrow x = -2$",
                        "is_correct": False,
                        "error_dim": "运算与符号粗心",
                        "feedback_tex": "❌ 左边的 $-8$ 跨过等号移到右边，负号必须变成**正号**（$+8$）！",
                    },
                    {
                        "key": "C",
                        "tex": "$4x - 3x = 6 + 8 \\Rightarrow x = 14$",
                        "is_correct": True,
                        "feedback_tex": "🎉 完美通关母题！移项变号与计算全部正确（$x = 14$）！请立即完成下方的同构变式选择题验真！",
                    },
                    {
                        "key": "D",
                        "tex": "$4x - 3x = 6 + 8 \\Rightarrow x = 12$",
                        "is_correct": False,
                        "error_dim": "运算与符号粗心",
                        "feedback_tex": "❌ 移项全对，但最后口算 $6 + 8$ 算错啦，再心算一下 $6 + 8$ 是多少？",
                    },
                ],
            },
        ],
        "variant": {
            "stem": "【当场变式验真 · 无提示独立点选】方程 $\\frac{x + 1}{2} - 1 = \\frac{x - 1}{4}$ 的解是？",
            "options": [
                {"key": "A", "tex": "$x = 1$"},
                {"key": "B", "tex": "$x = -1$"},
                {"key": "C", "tex": "$x = 3$（漏乘 $-1$ 易错解）"},
                {"key": "D", "tex": "$x = 5$"},
            ],
            "correct_option": "A",
            "accepted_answers": ["A", "1", "x=1"],
            "explanation": "两边同乘 $4$（勿漏乘 $-1$）：$2(x + 1) - 4 = x - 1 \\Rightarrow 2x - 2 = x - 1 \\Rightarrow x = 1$（选 **A**）。",
        },
    },
    "p2": {
        "id": "p2",
        "title": "防超纲护栏实测：经典鸡兔同笼（小学算术 vs 初中方程自动切换选项）",
        "grade_tag": "小学五年级算术法 / 初中七年级方程法",
        "kp_id": "arith_assumption",
        "type": "word_problem",
        "symbolic_eq": "4*x + 2*(35 - x) = 94",
        "stem": "笼子里有若干只鸡和兔。从上面数，有 $35$ 个头；从下面数，有 $94$ 只脚。请问其中**兔**有多少只？",
        "answer": "12",
        "accepted_answers": ["12", "B"],
        "final_options": [
            {"key": "A", "tex": "$10$ 只"},
            {"key": "B", "tex": "$12$ 只"},
            {"key": "C", "tex": "$23$ 只（算成了鸡的只数）"},
            {"key": "D", "tex": "$14$ 只"},
        ],
        "correct_option": "B",
        "explanation_tex": "假设 $35$ 只全是鸡，共 $35 \\times 2 = 70$ 只脚，少算了 $94 - 70 = 24$ 只脚，每只兔少算 $4 - 2 = 2$ 只脚，故兔有 $24 \\div 2 = 12$ 只（选 **B**）。",
        "handwriting_samples": [
            {
                "id": "hw_p2_eq",
                "label": "📸 拍手写草稿：列未知数方程（测试小学防超纲拦截）",
                "ink_lines": ["4x + 2(35 - x) = 94", "2x = 24", "x = 12"],
            }
        ],
        "mcq_steps_elementary": [
            {
                "level": 1,
                "stage": "L1 审题与方法选择（小学防超纲护栏生效中）",
                "prompt_tex": "已知鸡和兔共 $35$ 个头、$94$ 只脚。在**小学算术思维阶段**，第一步我们应该怎么破题？",
                "options": [
                    {
                        "key": "A",
                        "tex": "使用【假设法】：先假设笼子里 $35$ 只全都是鸡，算出应该有几只脚",
                        "is_correct": True,
                        "feedback_tex": "✅ 完全符合小学新课标算术思维！假设全是同一种动物，就能一眼看出脚数的差额！",
                    },
                    {
                        "key": "B",
                        "tex": "直接用总脚数除以总头数：$94 \\div 35$",
                        "is_correct": False,
                        "error_dim": "模型迁移卡壳",
                        "feedback_tex": "❌ $94 \\div 35$ 除不尽哦，因为鸡和兔的脚数不一样，不能平均分！试试假设法？",
                    },
                    {
                        "key": "C",
                        "tex": "用 $94 \\div 4$ 直接算出兔子数量",
                        "is_correct": False,
                        "error_dim": "审题漏看隐含条件",
                        "feedback_tex": "❌ $94$ 只脚里还混着鸡的脚呢，不能直接除以 $4$！",
                    },
                    {
                        "key": "D",
                        "tex": "设兔有 $x$ 只、鸡有 $y$ 只，列二元一次方程组 $\\begin{cases}x+y=35\\\\4x+2y=94\\end{cases}$",
                        "is_correct": False,
                        "is_out_of_syllabus": True,
                        "error_dim": "模型迁移卡壳",
                        "feedback_tex": "🚧 **新课标防超纲护栏拦截**：二元一次方程组是初中八年级内容！当前家长端已锁定【小学五年级·算术护栏】，校内考试要求用**假设法**拿步骤分，请选算术思路！",
                    },
                ],
            },
            {
                "level": 2,
                "stage": "L2 计算假设脚数差",
                "prompt_tex": "如果假设 $35$ 只**全都是鸡**（每只鸡 $2$ 只脚），算出的脚数比实际的 $94$ 只脚**少了多少只**？",
                "options": [
                    {
                        "key": "A",
                        "tex": "$35 \\times 2 = 70$（只），比实际少了 $94 - 70 = 24$（只）脚",
                        "is_correct": True,
                        "feedback_tex": "✅ 算得又快又准！总共少算了 $24$ 只脚。",
                    },
                    {
                        "key": "B",
                        "tex": "$35 \\times 4 = 140$（只），比实际少了 $46$ 只脚",
                        "is_correct": False,
                        "error_dim": "审题漏看隐含条件",
                        "feedback_tex": "❌ 每只鸡是 $2$ 只脚不是 $4$ 只脚哦（$\\times 4$ 是假设全是兔）！",
                    },
                    {
                        "key": "C",
                        "tex": "$35 \\times 2 = 70$（只），比实际少了 $94 - 70 = 14$（只）脚",
                        "is_correct": False,
                        "error_dim": "运算与符号粗心",
                        "feedback_tex": "❌ 减法口算粗心啦！再算一遍 $94 - 70$ 等于二十几？",
                    },
                    {
                        "key": "D",
                        "tex": "$94 - 35 = 59$（只）脚",
                        "is_correct": False,
                        "error_dim": "概念公式遗忘",
                        "feedback_tex": "❌ 头和脚单位不同，不能直接用 $94$ 只脚减 $35$ 个头，要先算 $35 \\times 2$！",
                    },
                ],
            },
            {
                "level": 3,
                "stage": "L3 单只脚数差归因与终局求解",
                "prompt_tex": "为什么会少算这 $24$ 只脚？因为把每只兔（$4$ 脚）当成鸡（$2$ 脚）每只少算 $2$ 只脚。那么**兔**有几只？",
                "options": [
                    {
                        "key": "A",
                        "tex": "$24 \\div (4 + 2) = 4$（只）",
                        "is_correct": False,
                        "error_dim": "概念公式遗忘",
                        "feedback_tex": "❌ 每把一只兔看成鸡，是少算了 $4 - 2 = 2$ 只脚，不是 $4 + 2$ 哦！",
                    },
                    {
                        "key": "B",
                        "tex": "$24 \\div (4 - 2) = 12$（只）兔",
                        "is_correct": True,
                        "feedback_tex": "🎉 漂亮！不用方程轻松破题：兔有 $12$ 只（鸡有 $35 - 12 = 23$ 只）！快完成下方变式选择题验真吧！",
                    },
                    {
                        "key": "C",
                        "tex": "$35 - 12 = 23$（只）兔",
                        "is_correct": False,
                        "error_dim": "审题漏看隐含条件",
                        "feedback_tex": "❌ 小心张冠李戴！假设全是鸡时，用 $24 \\div 2 = 12$ 直接求出来的就是**兔**，$23$ 是鸡的只数哦！",
                    },
                    {
                        "key": "D",
                        "tex": "$24 \\div 4 = 6$（只）兔",
                        "is_correct": False,
                        "error_dim": "模型迁移卡壳",
                        "feedback_tex": "❌ 每只兔子已经被算作 $2$ 只鸡脚了，只少算了 $4 - 2 = 2$ 只脚，所以应该除以 $2$ 而不是除以 $4$！",
                    },
                ],
            },
        ],
        "mcq_steps_middle": [
            {
                "level": 1,
                "stage": "L1 代数设元建模（初中方程护栏）",
                "prompt_tex": "题目求**兔**有多少只。设兔有 $x$ 只，鸡和兔共 $35$ 个头，则鸡的只数与等量关系方程应列为？",
                "options": [
                    {
                        "key": "A",
                        "tex": "鸡有 $(35 - x)$ 只，方程为 $4x + 2(35 - x) = 94$",
                        "is_correct": True,
                        "feedback_tex": "✅ 代数建模一步到位！兔脚 $4x$ 加鸡脚 $2(35 - x)$ 等于总脚数 $94$。",
                    },
                    {
                        "key": "B",
                        "tex": "鸡有 $(35 - x)$ 只，方程为 $2x + 4(35 - x) = 94$",
                        "is_correct": False,
                        "error_dim": "审题漏看隐含条件",
                        "feedback_tex": "❌ 脚数乘反啦！你设的是**兔**有 $x$ 只，兔子有 $4$ 只脚，所以应该是 $4x$ 而不是 $2x$！",
                    },
                    {
                        "key": "C",
                        "tex": "鸡有 $(x - 35)$ 只，方程为 $4x + 2(x - 35) = 94$",
                        "is_correct": False,
                        "error_dim": "概念公式遗忘",
                        "feedback_tex": "❌ 总数是 $35$，兔是 $x$ 只，剩下的鸡应该是 `总数 - 兔`，即 $(35 - x)$ 而不是 $(x - 35)$！",
                    },
                    {
                        "key": "D",
                        "tex": "$4x + 2x = 94$",
                        "is_correct": False,
                        "error_dim": "审题漏看隐含条件",
                        "feedback_tex": "❌ 鸡和兔的数量不一定相等，不能都设为 $x$ 只哦！",
                    },
                ],
            },
            {
                "level": 2,
                "stage": "L2 去括号与求解验证",
                "prompt_tex": "化简方程 $4x + 2(35 - x) = 94$，正确的展开与解 $x$ 是？",
                "options": [
                    {
                        "key": "A",
                        "tex": "$4x + 70 - x = 94 \\Rightarrow 3x = 24 \\Rightarrow x = 8$",
                        "is_correct": False,
                        "error_dim": "概念公式遗忘",
                        "feedback_tex": "❌ 去括号漏乘啦！$2(35 - x)$ 展开应该是 $70 - 2x$，不是 $70 - x$！",
                    },
                    {
                        "key": "B",
                        "tex": "$4x + 70 - 2x = 94 \\Rightarrow 2x = 24 \\Rightarrow x = 12$",
                        "is_correct": True,
                        "feedback_tex": "🎉 完美解出 $x = 12$（兔有 $12$ 只）！请继续点选下方变式题完成真掌握认证！",
                    },
                    {
                        "key": "C",
                        "tex": "$4x + 70 + 2x = 94 \\Rightarrow 6x = 24 \\Rightarrow x = 4$",
                        "is_correct": False,
                        "error_dim": "运算与符号粗心",
                        "feedback_tex": "❌ 括号里是减号，展开后应该是 $-2x$ 而不是 $+2x$！",
                    },
                    {
                        "key": "D",
                        "tex": "$2x = 94 + 70 \\Rightarrow x = 82$",
                        "is_correct": False,
                        "error_dim": "运算与符号粗心",
                        "feedback_tex": "❌ 左边的 $+70$ 移项到右边要变号为 $-70$（$94 - 70 = 24$）！",
                    },
                ],
            },
        ],
        "variant": {
            "stem": "【当场变式验真】停车场里自行车（$2$ 轮）和三轮车（$3$ 轮）共 $10$ 辆，总共有 $26$ 个轮子。请问**三轮车**有几辆？",
            "options": [
                {"key": "A", "tex": "$4$ 辆（算成了自行车）"},
                {"key": "B", "tex": "$5$ 辆"},
                {"key": "C", "tex": "$6$ 辆"},
                {"key": "D", "tex": "$8$ 辆"},
            ],
            "correct_option": "C",
            "accepted_answers": ["C", "6", "6辆"],
            "explanation": "假设 $10$ 辆全是自行车共 $20$ 个轮子，少算了 $26 - 20 = 6$ 个轮子，故三轮车有 $6 \\div (3 - 2) = 6$ 辆（选 **C**）。",
        },
    },
    "p3": {
        "id": "p3",
        "title": "几何辅助线破题：三角形中线取值范围（倍长中线）",
        "grade_tag": "初中八年级 · 人教版全等三角形",
        "kp_id": "geo_median_auxiliary",
        "type": "geometry",
        "symbolic_eq": None,
        "stem": "在 $\\triangle ABC$ 中，已知 $AB = 8$，$AC = 6$，$AD$ 是 $BC$ 边上的中线。求中线 $AD$ 长度的取值范围。",
        "answer": "1<AD<7",
        "accepted_answers": ["1<ad<7", "B"],
        "final_options": [
            {"key": "A", "tex": "$2 < AD < 14$（忘除以 $2$）"},
            {"key": "B", "tex": "$1 < AD < 7$"},
            {"key": "C", "tex": "$1 \\le AD \\le 7$"},
            {"key": "D", "tex": "$2 < AD < 7$"},
        ],
        "correct_option": "B",
        "explanation_tex": "倍长 $AD$ 至 $E$ 使 $DE=AD$，连 $BE$，由 $\\text{SAS}$ 证 $\\triangle ADC \\cong \\triangle EDB$ 得 $BE=AC=6$。在 $\\triangle ABE$ 中 $8-6 < 2AD < 8+6 \\Rightarrow 1 < AD < 7$（选 **B**）。",
        "handwriting_samples": [],
        "mcq_steps": [
            {
                "level": 1,
                "stage": "L1 审题识模型（如何添辅助线？）",
                "prompt_tex": "已知 $AB=8, AC=6$，$AD$ 是 $BC$ 边上的**中线**（即 $BD = CD$）。为了把分散的 $AB, AC, AD$ 集中到一个三角形里求范围，应该添哪条经典辅助线？",
                "options": [
                    {
                        "key": "A",
                        "tex": "过点 $A$ 作 $AE \\perp BC$ 于点 $E$（作高线）",
                        "is_correct": False,
                        "error_dim": "模型迁移卡壳",
                        "feedback_tex": "❌ 题目没有任何角度或垂直条件，作高线无法把 $AC=6$ 转移过去哦！紧盯**“中点 $D$”**想全等模型！",
                    },
                    {
                        "key": "B",
                        "tex": "【倍长中线】：延长 $AD$ 至点 $E$，使 $DE = AD$，连接 $BE$",
                        "is_correct": True,
                        "feedback_tex": "✅ 一眼命中核心模型！见到中线求范围，首选**倍长中线**构造全等三角形搬运边长！",
                    },
                    {
                        "key": "C",
                        "tex": "不用添辅助线，直接在 $\\triangle ABC$ 里套 $8 - 6 < AD < 8 + 6$",
                        "is_correct": False,
                        "error_dim": "概念公式遗忘",
                        "feedback_tex": "❌ 三边关系只能用于**同一个三角形的三条边**！$AB, AC, AD$ 并不围成一个三角形哦。",
                    },
                    {
                        "key": "D",
                        "tex": "作 $\\angle BAC$ 的角平分线交 $BC$ 于 $F$",
                        "is_correct": False,
                        "error_dim": "模型迁移卡壳",
                        "feedback_tex": "❌ 角平分线用不上中点 $BD = CD$ 这个核心条件，试试延长中线 $AD$ 一倍？",
                    },
                ],
            },
            {
                "level": 2,
                "stage": "L2 全等边长转移",
                "prompt_tex": "延长 $AD$ 到 $E$ 使 $DE = AD$（此时 $AE = 2AD$）并连 $BE$ 后，利用哪条全等判定可把 $AC = 6$ 转移到 $BE$ 上？",
                "options": [
                    {
                        "key": "A",
                        "tex": "由 $CD=BD,\\ \\angle ADC=\\angle EDB$（对顶角）$,\\ AD=ED$，证 $\\triangle ADC \\cong \\triangle EDB\\ (\\text{SAS})$，得 $BE = AC = 6$",
                        "is_correct": True,
                        "feedback_tex": "✅ 严谨规范！两边夹一对顶角（$\\text{SAS}$），成功将 $AC = 6$ 搬家到了 $BE = 6$！",
                    },
                    {
                        "key": "B",
                        "tex": "由 $\\text{SSA}$ 判定 $\\triangle ADC \\cong \\triangle EDB$",
                        "is_correct": False,
                        "error_dim": "概念公式遗忘",
                        "feedback_tex": "❌ 几何里没有 $\\text{SSA}$ 全等判定定理哦！这里的对顶角刚好夹在两组相等边中间，应该叫什么？",
                    },
                    {
                        "key": "C",
                        "tex": "证得 $BE = AB = 8$",
                        "is_correct": False,
                        "error_dim": "运算与符号粗心",
                        "feedback_tex": "❌ $\\triangle EDB$ 是和 $\\triangle ADC$ 全等，所以 $BE$ 对应的边是 $AC = 6$，不是 $AB = 8$ 哦！",
                    },
                    {
                        "key": "D",
                        "tex": "证得 $AE = AC = 6$",
                        "is_correct": False,
                        "error_dim": "审题漏看隐含条件",
                        "feedback_tex": "❌ $AE = 2AD$ 是我们延长出来的边，对应相等的是 $BE = AC = 6$！",
                    },
                ],
            },
            {
                "level": 3,
                "stage": "L3 三边关系不等式与系数还原",
                "prompt_tex": "现在在 $\\triangle ABE$ 中，三边长分别为 $AB = 8$、$BE = 6$、$AE = 2AD$。由此可求出 **$AD$** 的取值范围是？",
                "options": [
                    {
                        "key": "A",
                        "tex": "$8 - 6 < AD < 8 + 6 \\Rightarrow 2 < AD < 14$",
                        "is_correct": False,
                        "error_dim": "步骤书写不规范",
                        "feedback_tex": "❌ 临门一脚最容易犯的错！$\\triangle ABE$ 的第三边是 $AE = 2AD$，所以 $2 < 2AD < 14$，别忘了两边同除以 $2$！",
                    },
                    {
                        "key": "B",
                        "tex": "$8 - 6 < 2AD < 8 + 6 \\Rightarrow 2 < 2AD < 14 \\Rightarrow 1 < AD < 7$",
                        "is_correct": True,
                        "feedback_tex": "🎉 满分几何逻辑！牢记最后除以 $2$，得出 $1 < AD < 7$！快拿下底部的同构变式题吧！",
                    },
                    {
                        "key": "C",
                        "tex": "$1 \\le AD \\le 7$",
                        "is_correct": False,
                        "error_dim": "概念公式遗忘",
                        "feedback_tex": "❌ 三角形两边之和**严格大于**第三边，不能取等号（取等号三点共线就构不成三角形啦）！",
                    },
                    {
                        "key": "D",
                        "tex": "$2 < AD < 7$",
                        "is_correct": False,
                        "error_dim": "运算与符号粗心",
                        "feedback_tex": "❌ 右边 $14 \\div 2 = 7$ 除以了 $2$，左边 $2 \\div 2$ 也必须同步除以 $2$ 变成 $1$ 哦！",
                    },
                ],
            },
        ],
        "variant": {
            "stem": "【当场变式验真】在 $\\triangle ABC$ 中，$AB = 10$，$AC = 4$，$AD$ 是 $BC$ 边上的中线，则中线 $AD$ 能取到的**最大整数值**是多少？",
            "options": [
                {"key": "A", "tex": "$13$（忘除以 $2$）"},
                {"key": "B", "tex": "$7$（忽略了严格小于号 $<$）"},
                {"key": "C", "tex": "$6$"},
                {"key": "D", "tex": "$5$"},
            ],
            "correct_option": "C",
            "accepted_answers": ["C", "6"],
            "explanation": "由倍长中线得 $10 - 4 < 2AD < 10 + 4 \\Rightarrow 3 < AD < 7$，严格小于 $7$ 的最大整数为 $6$（选 **C**）。",
        },
    },
    "p4": {
        "id": "p4",
        "title": "审题隐含条件陷阱：含参一元一次方程定义",
        "grade_tag": "初中七年级 · 期中高频压轴易错",
        "kp_id": "alg_param_linear",
        "type": "concept_trap",
        "symbolic_eq": None,
        "stem": "已知 $$(a - 2)x^{|a| - 1} + 8 = 0$$ 是关于 $x$ 的一元一次方程，求该方程的解 $x$ 的值。",
        "answer": "2",
        "accepted_answers": ["2", "D"],
        "final_options": [
            {"key": "A", "tex": "$x = -2$（混淆了参数 $a$ 与解 $x$）"},
            {"key": "B", "tex": "$x = \\pm 2$（漏看系数不为 $0$）"},
            {"key": "C", "tex": "无解（误取 $a = 2$）"},
            {"key": "D", "tex": "$x = 2$"},
        ],
        "correct_option": "D",
        "explanation_tex": "由 $|a| - 1 = 1$ 且隐含限制 $a - 2 \\neq 0$ 得 $a = -2$。代回原方程得 $-4x + 8 = 0 \\Rightarrow x = 2$（选 **D**）。",
        "handwriting_samples": [],
        "mcq_steps": [
            {
                "level": 1,
                "stage": "L1 审题挖掘隐含限制",
                "prompt_tex": "要使 $(a - 2)x^{|a| - 1} + 8 = 0$ 成为“关于 $x$ 的**一元一次方程**”，参数 $a$ 必须满足什么条件？",
                "options": [
                    {
                        "key": "A",
                        "tex": "只需要未知数次数等于 $1$，即 $|a| - 1 = 1$",
                        "is_correct": False,
                        "error_dim": "审题漏看隐含条件",
                        "feedback_tex": "❌ 90% 的同学都栽在这里！如果 $x$ 前面的系数 $(a - 2)$ 刚好等于 $0$，$0 \\cdot x + 8 = 0$ 里还有未知数 $x$ 吗？",
                    },
                    {
                        "key": "B",
                        "tex": "必须**同时满足**两个条件：① 次数 $|a| - 1 = 1$；② 一次项系数 $a - 2 \\neq 0$",
                        "is_correct": True,
                        "feedback_tex": "✅ 火眼金睛！死死守住了“最高次项系数不能为 $0$”这条隐含铁律！",
                    },
                    {
                        "key": "C",
                        "tex": "次数 $|a| - 1 = 0$ 且 $a - 2 \\neq 0$",
                        "is_correct": False,
                        "error_dim": "概念公式遗忘",
                        "feedback_tex": "❌ “一元**一次**方程”要求 $x$ 的指数等于 $1$，如果指数是 $0$ 就变成常数啦！",
                    },
                    {
                        "key": "D",
                        "tex": "$a - 2 = 1$",
                        "is_correct": False,
                        "error_dim": "概念公式遗忘",
                        "feedback_tex": "❌ 系数 $(a-2)$ 只要不等于 $0$ 即可，不需要等于 $1$；真正必须等于 $1$ 的是指数 $|a|-1$！",
                    },
                ],
            },
            {
                "level": 2,
                "stage": "L2 参数筛选与代回求解",
                "prompt_tex": "由 $|a| - 1 = 1$ 解得 $a = \\pm 2$，结合 $a - 2 \\neq 0$ 筛出合法的 $a$ 并代回原方程，最终求得 **$x$** 等于多少？",
                "options": [
                    {
                        "key": "A",
                        "tex": "$a = -2$，到此结束，所以答案选 $-2$",
                        "is_correct": False,
                        "error_dim": "审题漏看隐含条件",
                        "feedback_tex": "❌ 看清题目最后一句话问的是什么！题目求的是**方程的解 $x$**，不是求参数 $a$ 哦！把 $a = -2$ 代回去算出 $x$！",
                    },
                    {
                        "key": "B",
                        "tex": "$a = -2$，代回得 $(-2 - 2)x + 8 = 0 \\Rightarrow -4x + 8 = 0 \\Rightarrow x = -2$",
                        "is_correct": False,
                        "error_dim": "运算与符号粗心",
                        "feedback_tex": "❌ 代回得 $-4x + 8 = 0$ 完全正确！但移项后 $-4x = -8$，两边同除以 $-4$，负负得正，$x$ 应该是正数还是负数？",
                    },
                    {
                        "key": "C",
                        "tex": "$a = 2$，代回得 $0 \\cdot x + 8 = 0$，无解",
                        "is_correct": False,
                        "error_dim": "审题漏看隐含条件",
                        "feedback_tex": "❌ $a = 2$ 已经被 $a - 2 \\neq 0$ 淘汰掉啦，只能取 $a = -2$！",
                    },
                    {
                        "key": "D",
                        "tex": "$a = -2$，代回得 $-4x + 8 = 0 \\Rightarrow x = 2$",
                        "is_correct": True,
                        "feedback_tex": "🎉 太精彩了！既避开了系数为 $0$ 的陷阱，又看清了题目求 $x$ 而不是求 $a$（得 $x = 2$）！快去拿下变式题！",
                    },
                ],
            },
        ],
        "variant": {
            "stem": "【当场变式验真】若 $(m - 3)x^{|m| - 2} - 6 = 0$ 是关于 $x$ 的一元一次方程，则方程的解 $x$ 为？",
            "options": [
                {"key": "A", "tex": "$x = -3$（答成了参数 $m$）"},
                {"key": "B", "tex": "$x = -1$"},
                {"key": "C", "tex": "$x = 1$（符号粗心）"},
                {"key": "D", "tex": "$x = \\pm 1$"},
            ],
            "correct_option": "B",
            "accepted_answers": ["B", "-1", "x=-1"],
            "explanation": "$|m| - 2 = 1$ 且 $m - 3 \\neq 0 \\Rightarrow m = -3$，代回得 $-6x - 6 = 0 \\Rightarrow x = -1$（选 **B**）。",
        },
    },
}


# ==================== 模拟拍题图片库（零键盘拍练习册原题直接识别出完整 ABCD 苏格拉底树） ====================

PHOTO_WORKSHEET_SAMPLES: Dict[str, Dict[str, Any]] = {
    "photo_pythagoras": {
        "title": "拍题识图：直角三角形折叠勾股求边长",
        "type": "geometry",
        "grade_tag": "八年级勾股定理 · 练习册实拍识图",
        "kp_id": "geo_median_auxiliary",
        "stem": "如图，在 $\\text{Rt}\\triangle ABC$ 中，$\\angle C = 90^\\circ$，$AC = 6$，$BC = 8$。将 $\\triangle ABC$ 沿 $AD$ 折叠，使点 $C$ 恰好落在斜边 $AB$ 上的点 $E$ 处，求 $CD$ 的长。",
        "answer": "3",
        "correct_option": "B",
        "final_options": [
            {"key": "A", "tex": "$CD = 2$"},
            {"key": "B", "tex": "$CD = 3$"},
            {"key": "C", "tex": "$CD = 4$"},
            {"key": "D", "tex": "$CD = 5$"},
        ],
        "explanation": "由勾股定理得 $AB = \\sqrt{6^2 + 8^2} = 10$。折叠全等得 $AE = AC = 6, DE = CD = x$，则 $BE = 10 - 6 = 4, BD = 8 - x$。在 $\\text{Rt}\\triangle BDE$ 中，$x^2 + 4^2 = (8 - x)^2$，解得 $x = 3$（选 **B**）。",
        "mcq_steps": [
            {
                "level": 1,
                "stage": "L1 审题与斜边计算",
                "prompt_tex": "已知 $\\text{Rt}\\triangle ABC$ 中两直角边 $AC=6, BC=8$，且沿 $AD$ 折叠使 $C$ 落在 $AB$ 上的 $E$ 处。由勾股定理和折叠对称性可直接得出？",
                "options": [
                    {
                        "key": "A",
                        "tex": "斜边 $AB = 10$，折叠后 $AE = AC = 6$，所以剩余线段 $BE = 10 - 6 = 4$",
                        "is_correct": True,
                        "feedback_tex": "✅ 漂亮！勾股数 $6, 8, 10$ 秒出斜边，并用折叠全等求出 $BE = 4$！",
                    },
                    {
                        "key": "B",
                        "tex": "斜边 $AB = 6 + 8 = 14$",
                        "is_correct": False,
                        "error_dim": "概念公式遗忘",
                        "feedback_tex": "❌ 直角三角形斜边要用勾股定理 $AB = \\sqrt{AC^2 + BC^2}$，不能把两直角边直接相加哦！",
                    },
                    {
                        "key": "C",
                        "tex": "折叠后点 $E$ 一定是斜边 $AB$ 的中点，所以 $BE = 5$",
                        "is_correct": False,
                        "error_dim": "审题漏看隐含条件",
                        "feedback_tex": "❌ 只有等腰直角三角形折叠才会落到中点！这里 $AE = AC = 6$，而 $AB = 10$，所以 $E$ 不是中点。",
                    },
                    {
                        "key": "D",
                        "tex": "折叠后 $BE = BC = 8$",
                        "is_correct": False,
                        "error_dim": "模型迁移卡壳",
                        "feedback_tex": "❌ 沿 $AD$ 折叠的是 $\\triangle ACD$，所以是 $AE = AC = 6$，不是 $BE = BC$！",
                    },
                ],
            },
            {
                "level": 2,
                "stage": "L2 勾股方程建模求解",
                "prompt_tex": "设所求 $CD = x$，由折叠知 $DE = CD = x$，且 $BD = 8 - x$，$\\angle DEB = \\angle C = 90^\\circ$。在 $\\text{Rt}\\triangle BDE$ 中列勾股方程求解正确的是？",
                "options": [
                    {
                        "key": "A",
                        "tex": "$x^2 + (8 - x)^2 = 4^2$",
                        "is_correct": False,
                        "error_dim": "概念公式遗忘",
                        "feedback_tex": "❌ 看清谁是斜边！$\\angle DEB = 90^\\circ$，它对面的 $BD = (8 - x)$ 才是 $\\text{Rt}\\triangle BDE$ 的斜边哦！",
                    },
                    {
                        "key": "B",
                        "tex": "$x^2 + 4^2 = (8 - x)^2 \\Rightarrow 16 = 64 - 16x \\Rightarrow x = 3$",
                        "is_correct": True,
                        "feedback_tex": "🎉 完美破题！折叠问题核心就是“设未知数集中到小直角三角形列勾股方程”，解得 $CD = 3$！",
                    },
                    {
                        "key": "C",
                        "tex": "$x^2 + 4^2 = 8^2 - x^2 \\Rightarrow 2x^2 = 48$",
                        "is_correct": False,
                        "error_dim": "概念公式遗忘",
                        "feedback_tex": "❌ 完全平方公式展开错了！$(8 - x)^2 = 64 - 16x + x^2$，可不是 $8^2 - x^2$ 哦！",
                    },
                    {
                        "key": "D",
                        "tex": "$x + 4 = 8 - x \\Rightarrow x = 2$",
                        "is_correct": False,
                        "error_dim": "概念公式遗忘",
                        "feedback_tex": "❌ 直角三角形三边是**平方和**相等（$a^2 + b^2 = c^2$），不是边长直接相加等于斜边！",
                    },
                ],
            },
        ],
        "variant_stem": "【当场变式验真】在 $\\text{Rt}\\triangle ABC$ 中，$\\angle C = 90^\\circ, AC = 3, BC = 4$，沿 $AD$ 折叠使 $C$ 落在斜边 $AB$ 上的 $E$ 处，则 $CD$ 的长为？",
        "variant_options": [
            {"key": "A", "tex": "$1$"},
            {"key": "B", "tex": "$\\frac{3}{2}$"},
            {"key": "C", "tex": "$2$"},
            {"key": "D", "tex": "$\\frac{5}{2}$"},
        ],
        "variant_correct": "B",
        "variant_explanation": "$AB = 5 \\Rightarrow BE = 5 - 3 = 2$。设 $CD = DE = x$，则 $x^2 + 2^2 = (4 - x)^2 \\Rightarrow 4 = 16 - 8x \\Rightarrow x = \\frac{3}{2}$（选 **B**）。",
    },
    "photo_frac_zero": {
        "title": "拍题识图：分式值为零的分母隐含陷阱",
        "type": "concept_trap",
        "grade_tag": "八年级分式 · 错题本拍照识图",
        "kp_id": "alg_param_linear",
        "stem": "若分式 $$\\frac{|x| - 3}{x - 3}$$ 的值为 $0$，则 $x$ 的值为多少？",
        "answer": "-3",
        "correct_option": "A",
        "final_options": [
            {"key": "A", "tex": "$x = -3$"},
            {"key": "B", "tex": "$x = 3$"},
            {"key": "C", "tex": "$x = \\pm 3$（漏查分母不为 $0$）"},
            {"key": "D", "tex": "$x = 0$"},
        ],
        "explanation": "分式值为 $0$ 必须满足【分子 $= 0$ 且分母 $\\neq 0$】：由 $|x| - 3 = 0$ 得 $x = \\pm 3$，又 $x - 3 \\neq 0 \\Rightarrow x \\neq 3$，故 $x = -3$（选 **A**）。",
        "mcq_steps": [
            {
                "level": 1,
                "stage": "L1 分式值为零的双重条件",
                "prompt_tex": "要使分式 $\\frac{A}{B} = 0$，分子 $A$ 与分母 $B$ 必须同时满足什么条件？",
                "options": [
                    {
                        "key": "A",
                        "tex": "只要分子 $|x| - 3 = 0$ 即可",
                        "is_correct": False,
                        "error_dim": "审题漏看隐含条件",
                        "feedback_tex": "❌ 危险！如果分子为 $0$ 的同时分母也变成了 $0$（变成 $\\frac{0}{0}$），分式根本无意义！",
                    },
                    {
                        "key": "B",
                        "tex": "分子 $|x| - 3 = 0$ **且** 分母 $x - 3 \\neq 0$",
                        "is_correct": True,
                        "feedback_tex": "✅ 完全正确！分式值为零永远要记住“分子为零、分母不为零”双保险！",
                    },
                    {
                        "key": "C",
                        "tex": "分母 $x - 3 = 0$",
                        "is_correct": False,
                        "error_dim": "概念公式遗忘",
                        "feedback_tex": "❌ 分母等于 $0$ 时分式无意义，除数永远不能是 $0$！",
                    },
                    {
                        "key": "D",
                        "tex": "分子和分母相等，即 $|x| - 3 = x - 3$",
                        "is_correct": False,
                        "error_dim": "概念公式遗忘",
                        "feedback_tex": "❌ 分子等于分母（且不为 $0$）时分式的值是 $1$，不是 $0$ 哦！",
                    },
                ],
            },
            {
                "level": 2,
                "stage": "L2 排除增根锁定唯一解",
                "prompt_tex": "由 $|x| - 3 = 0$ 得 $x = 3$ 或 $x = -3$，再用 $x - 3 \\neq 0$ 过滤后，唯一正确的解是？",
                "options": [
                    {
                        "key": "A",
                        "tex": "$x = -3$",
                        "is_correct": True,
                        "feedback_tex": "🎉 漂亮避坑！排除令分母为 $0$ 的 $x=3$，唯一解为 $x = -3$！",
                    },
                    {
                        "key": "B",
                        "tex": "$x = \\pm 3$",
                        "is_correct": False,
                        "error_dim": "审题漏看隐含条件",
                        "feedback_tex": "❌ 当 $x = 3$ 时分母 $3 - 3 = 0$ 无意义，必须舍去 $x = 3$！",
                    },
                    {
                        "key": "C",
                        "tex": "$x = 3$",
                        "is_correct": False,
                        "error_dim": "审题漏看隐含条件",
                        "feedback_tex": "❌ $x = 3$ 刚好让分母 $x - 3 = 0$，这正是要舍去的那个假解！",
                    },
                    {
                        "key": "D",
                        "tex": "无解",
                        "is_correct": False,
                        "error_dim": "运算与符号粗心",
                        "feedback_tex": "❌ 当 $x = -3$ 时，分母 $-3 - 3 = -6 \\neq 0$，分子 $|-3| - 3 = 0$，完全合法哦！",
                    },
                ],
            },
        ],
        "variant_stem": "【当场变式验真】若分式 $\\frac{x^2 - 4}{x + 2}$ 的值为 $0$，则 $x$ 的值为？",
        "variant_options": [
            {"key": "A", "tex": "$x = \\pm 2$"},
            {"key": "B", "tex": "$x = -2$"},
            {"key": "C", "tex": "$x = 2$"},
            {"key": "D", "tex": "$x = 4$"},
        ],
        "variant_correct": "C",
        "variant_explanation": "由 $x^2 - 4 = 0$ 得 $x = \\pm 2$，又分母 $x + 2 \\neq 0 \\Rightarrow x \\neq -2$，故 $x = 2$（选 **C**）。",
    },
    "photo_linear_eq": {
        "title": "拍题识图：去括号与去分母综合方程",
        "type": "equation",
        "grade_tag": "七年级代数 · 作业本拍照识图",
        "kp_id": "alg_linear_eq_denom",
        "symbolic_eq": "(3*x + 1)/2 - 2 = (x - 1)/3",
        "stem": "解方程：$$\\frac{3x + 1}{2} - 2 = \\frac{x - 1}{3}$$",
        "answer": "1",
        "correct_option": "A",
        "final_options": [
            {"key": "A", "tex": "$x = 1$"},
            {"key": "B", "tex": "$x = -1$"},
            {"key": "C", "tex": "$x = \\frac{5}{7}$（漏乘 $-2$）"},
            {"key": "D", "tex": "$x = 2$"},
        ],
        "explanation": "两边同乘 $6$ 得 $3(3x+1) - 12 = 2(x-1)$，去括号得 $9x + 3 - 12 = 2x - 2 \\Rightarrow 7x = 7 \\Rightarrow x = 1$（选 **A**）。",
        "mcq_steps": [
            {
                "level": 1,
                "stage": "L1 去分母防漏乘检查",
                "prompt_tex": "对方程 $\\frac{3x + 1}{2} - 2 = \\frac{x - 1}{3}$ 两边同乘最小公倍数 $6$ 去分母，哪一步是正确的？",
                "options": [
                    {
                        "key": "A",
                        "tex": "$3(3x + 1) - 2 = 2(x - 1)$",
                        "is_correct": False,
                        "error_dim": "步骤书写不规范",
                        "feedback_tex": "❌ 中间的常数 $-2$ 漏乘公倍数 $6$ 啦！$-2 \\times 6$ 应该是 $-12$！",
                    },
                    {
                        "key": "B",
                        "tex": "$3(3x + 1) - 12 = 2(x - 1)$",
                        "is_correct": True,
                        "feedback_tex": "✅ 漂亮！三项全乘 $6$ 且分子都套好了括号！",
                    },
                    {
                        "key": "C",
                        "tex": "$9x + 1 - 12 = 2x - 1$",
                        "is_correct": False,
                        "error_dim": "概念公式遗忘",
                        "feedback_tex": "❌ 没加括号导致分子里的常数 $+1$ 和 $-1$ 漏乘系数啦！",
                    },
                    {
                        "key": "D",
                        "tex": "$2(3x + 1) - 12 = 3(x - 1)$",
                        "is_correct": False,
                        "error_dim": "运算与符号粗心",
                        "feedback_tex": "❌ 约分系数反了：$6 \\div 2 = 3$，左边括号外应为 $3$！",
                    },
                ],
            },
            {
                "level": 2,
                "stage": "L2 去括号移项求解",
                "prompt_tex": "展开 $3(3x + 1) - 12 = 2(x - 1)$ 并移项合并，最终解出 $x$ 等于？",
                "options": [
                    {
                        "key": "A",
                        "tex": "$9x + 3 - 12 = 2x - 2 \\Rightarrow 7x = 7 \\Rightarrow x = 1$",
                        "is_correct": True,
                        "feedback_tex": "🎉 一步到位解出 $x = 1$！快完成下方的变式选择题锁定绿灯吧！",
                    },
                    {
                        "key": "B",
                        "tex": "$9x - 9 = 2x + 2 \\Rightarrow 7x = 11$",
                        "is_correct": False,
                        "error_dim": "运算与符号粗心",
                        "feedback_tex": "❌ 右边 $2(x - 1)$ 展开是 $2x - 2$，不是 $2x + 2$！",
                    },
                    {
                        "key": "C",
                        "tex": "$9x + 2x = -2 + 9 \\Rightarrow 11x = 7$",
                        "is_correct": False,
                        "error_dim": "运算与符号粗心",
                        "feedback_tex": "❌ 右边的 $2x$ 移到左边要变号为 $-2x$（$9x - 2x = 7x$）！",
                    },
                    {
                        "key": "D",
                        "tex": "$7x = -11$",
                        "is_correct": False,
                        "error_dim": "运算与符号粗心",
                        "feedback_tex": "❌ 左边 $-9$ 移到右边变 $+9$，所以右边是 $-2 + 9 = 7$，不是 $-11$！",
                    },
                ],
            },
        ],
        "variant_stem": "【当场变式验真】方程 $\\frac{2x - 1}{2} - 1 = \\frac{x + 1}{4}$ 的解是？",
        "variant_options": [
            {"key": "A", "tex": "$x = 1$"},
            {"key": "B", "tex": "$x = \\frac{7}{3}$"},
            {"key": "C", "tex": "$x = 3$"},
            {"key": "D", "tex": "$x = \\frac{5}{3}$"},
        ],
        "variant_correct": "B",
        "variant_explanation": "两边同乘 $4$ 得 $2(2x-1) - 4 = x + 1 \\Rightarrow 4x - 6 = x + 1 \\Rightarrow 3x = 7 \\Rightarrow x = \\frac{7}{3}$（选 **B**）。",
    },
}


def _generate_distractor_options(ans_str: str) -> Tuple[List[Dict[str, str]], str]:
    """根据标准答案自动生成高迷惑性 A/B/C/D 四个 TeX 选项，免除学生打字输入"""
    clean = ans_str.strip()
    try:
        val = Fraction(clean.replace("x=", "").strip())
        # 构造典型错因干扰项：相反数（符号错）、加减偏移（移项漏乘错）、倒数或邻近值
        cands = [val]
        for cand in [-val, val + 2, val - 2, val + 1, val * 2, val - 3]:
            if cand not in cands:
                cands.append(cand)
            if len(cands) == 4:
                break
        # 固定打乱顺序放到 B 或 C
        ordered = [cands[1], cands[0], cands[2], cands[3]]
        correct_key = "B"
        keys = ["A", "B", "C", "D"]
        opts = [
            {"key": keys[i], "tex": f"${format_fraction_tex(ordered[i])}$"}
            for i in range(4)
        ]
        return opts, correct_key
    except Exception:
        tex_ans = plain_math_to_tex(clean)
        opts = [
            {"key": "A", "tex": f"以上都不对 / 无法确定"},
            {"key": "B", "tex": f"${tex_ans}$（无等号/漏系数变形干扰项）" if "<" in clean else "条件不足无解"},
            {"key": "C", "tex": f"${tex_ans}$"},
            {"key": "D", "tex": f"与 ${tex_ans}$ 符号相反的结果"},
        ]
        # 确保 B 和 C 文字区分清晰
        if "<" in clean:
            le_tex = tex_ans.replace("<", "\\le ")
            opts[1]["tex"] = f"${le_tex}$（边界误取等号）"
        return opts, "C"


def build_autonomous_problem(payload: Dict[str, Any], problem_id: str) -> Dict[str, Any]:
    """
    将拍题图片 OCR 结果或家长录入题目自动转化为**全流程 A/B/C/D 选择题结构**，
    学生无需键盘输入任何公式即可完成苏格拉底引导、变式验真与限时测试！
    """
    # 若直接命中拍题预设模板
    preset_key = payload.get("photo_preset")
    if preset_key and preset_key in PHOTO_WORKSHEET_SAMPLES:
        tpl = PHOTO_WORKSHEET_SAMPLES[preset_key]
        return {
            "id": problem_id,
            "title": tpl["title"],
            "grade_tag": tpl["grade_tag"],
            "kp_id": payload.get("kp_id") or tpl["kp_id"],
            "type": tpl["type"],
            "is_custom": True,
            "symbolic_eq": tpl.get("symbolic_eq"),
            "stem": tpl["stem"],
            "answer": tpl["answer"],
            "accepted_answers": [tpl["answer"], tpl["correct_option"]],
            "final_options": tpl["final_options"],
            "correct_option": tpl["correct_option"],
            "explanation_tex": tpl["explanation"],
            "handwriting_samples": [],
            "mcq_steps": tpl["mcq_steps"],
            "variant": {
                "stem": tpl["variant_stem"],
                "options": tpl["variant_options"],
                "correct_option": tpl["variant_correct"],
                "accepted_answers": [tpl["variant_correct"]],
                "explanation": tpl["variant_explanation"],
            },
        }

    title = (payload.get("title") or "").strip()
    p_type = (payload.get("type") or "equation").strip()
    grade_tag = (payload.get("grade_tag") or "拍题识图入库").strip()
    kp_id = (payload.get("kp_id") or "alg_linear_eq_denom").strip()
    stem_raw = (payload.get("stem") or "").strip()
    symbolic_eq = (payload.get("symbolic_eq") or "").strip() or None
    answer_raw = (payload.get("answer") or "").strip()
    explanation_raw = (payload.get("explanation") or "").strip()

    if not stem_raw and not symbolic_eq:
        raise ValueError("请先拍照/上传题目图片或提供题目内容")

    if not stem_raw and symbolic_eq:
        stem_raw = f"解方程：$${plain_math_to_tex(symbolic_eq)}$$"

    if not title:
        clean_preview = re.sub(r"\$+|\\[a-zA-Z]+|[{}]", " ", stem_raw).strip()
        title = f"拍题入库：{clean_preview[:16]}" if clean_preview else "拍题识图数学题"

    parsed_eq = None
    if symbolic_eq:
        try:
            parsed_eq = SymbolicStepVerifier.parse_equation(symbolic_eq)
        except Exception:
            parsed_eq = None
    elif "=" in stem_raw and len(stem_raw) < 60:
        try:
            cand = re.sub(r"^解方程[:：]?\s*", "", stem_raw).strip("$ ")
            parsed_eq = SymbolicStepVerifier.parse_equation(cand)
            symbolic_eq = cand
            if "$" not in stem_raw:
                stem_raw = f"解方程：$${plain_math_to_tex(cand)}$$"
        except Exception:
            parsed_eq = None

    if parsed_eq and parsed_eq["degree"] == 1 and parsed_eq["root"] is not None and not answer_raw:
        answer_raw = format_fraction(parsed_eq["root"])

    if not answer_raw:
        answer_raw = "1"

    primary_ans = [t.strip() for t in re.split(r"[,，;；]", answer_raw) if t.strip()][0]
    final_opts, correct_opt = (
        (payload["final_options"], payload["correct_option"])
        if payload.get("final_options") and payload.get("correct_option")
        else _generate_distractor_options(primary_ans)
    )

    # 若外部多模态大模型已生成 mcq_steps 则直接采用，否则按符号特征/题型自动构建 A/B/C/D 选择题树
    mcq_steps = payload.get("mcq_steps")
    if not mcq_steps:
        mcq_steps = [
            {
                "level": 1,
                "stage": "L1 审题找突破口",
                "prompt_tex": "看完这道题的条件，第一步最稳妥的破题策略应该选哪项？",
                "options": [
                    {
                        "key": "A",
                        "tex": "不看限制条件直接凭感觉猜一个特殊数字代入",
                        "is_correct": False,
                        "error_dim": "审题漏看隐含条件",
                        "feedback_tex": "❌ 盲猜特殊值很容易漏掉隐含条件或算错符号哦！先找核心等量/定理关系。",
                    },
                    {
                        "key": "B",
                        "tex": (
                            "先观察分母/括号结构，利用等式基本性质去分母、去括号（注意每一项都不漏乘）"
                            if p_type == "equation"
                            else "圈出已知条件与隐含限制（如分母/系数不为 $0$、几何中点/折叠全等），建立核心关系式"
                        ),
                        "is_correct": True,
                        "feedback_tex": "✅ 破题方向完全正确！抓住了这道题最核心的结构特征！",
                    },
                    {
                        "key": "C",
                        "tex": "移项或者去括号时不用管正负号，先算完数字再说",
                        "is_correct": False,
                        "error_dim": "运算与符号粗心",
                        "feedback_tex": "❌ 符号错一步全盘皆输！移项和去括号必须第一时间盯紧正负号。",
                    },
                    {
                        "key": "D",
                        "tex": "直接跳过中间推导过程只蒙最终结果",
                        "is_correct": False,
                        "error_dim": "步骤书写不规范",
                        "feedback_tex": "❌ 跳步心算失误率极高，建议在下方手写草稿画板演算一步再选！",
                    },
                ],
            },
            {
                "level": 2,
                "stage": "L2 关键变形与终局选择",
                "prompt_tex": "请在下方的【手写草稿画板】动笔演算后，选出本题正确的最终结果：",
                "options": [
                    {
                        "key": opt["key"],
                        "tex": opt["tex"],
                        "is_correct": (opt["key"] == correct_opt),
                        "error_dim": "运算与符号粗心",
                        "feedback_tex": (
                            "🎉 演算完全正确！成功拿下母题，请继续点选下方变式题完成真掌握认证！"
                            if opt["key"] == correct_opt
                            else "❌ 这个结果掉进了符号或计算易错坑哦！在手写草稿板上再核对一下正负号与系数，重新选一次！"
                        ),
                    }
                    for opt in final_opts
                ],
            },
        ]

    # 构建 A/B/C/D 同构变式题
    if parsed_eq and parsed_eq["degree"] == 1 and parsed_eq["root"] is not None:
        new_root = int(parsed_eq["root"].numerator // parsed_eq["root"].denominator) + 2
        rhs_c = 2 * new_root - 3
        rhs_sign = f"+ {rhs_c}" if rhs_c >= 0 else f"- {abs(rhs_c)}"
        var_eq_plain = f"3(x - 1) = x {rhs_sign}"
        vp = SymbolicStepVerifier.parse_equation(var_eq_plain)
        v_ans = format_fraction(vp["root"])
        v_opts, v_corr = _generate_distractor_options(v_ans)
        var_tex = plain_math_to_tex(var_eq_plain)
        variant_obj = {
            "stem": f"【当场变式验真】方程 ${var_tex}$ 的解是？",
            "options": v_opts,
            "correct_option": v_corr,
            "accepted_answers": [v_corr, v_ans],
            "explanation": f"展开得 $3x - 3 = x {rhs_sign} \\Rightarrow 2x = {2*new_root} \\Rightarrow x = {v_ans}$（选 **{v_corr}**）。",
        }
    else:
        v_opts, v_corr = _generate_distractor_options(primary_ans)
        variant_obj = {
            "stem": f"【当场复盘验真】不看上方提示，独立确认《{title}》的正确选项是？",
            "options": v_opts,
            "correct_option": v_corr,
            "accepted_answers": [v_corr, primary_ans],
            "explanation": explanation_raw or f"正确选项为 **{v_corr}**（${plain_math_to_tex(primary_ans)}$）。",
        }

    return {
        "id": problem_id,
        "title": title,
        "grade_tag": grade_tag,
        "kp_id": kp_id,
        "type": p_type,
        "is_custom": True,
        "symbolic_eq": symbolic_eq,
        "stem": stem_raw,
        "answer": primary_ans,
        "accepted_answers": [correct_opt, primary_ans],
        "final_options": final_opts,
        "correct_option": correct_opt,
        "explanation_tex": explanation_raw or f"标准答案为选项 **{correct_opt}**（${plain_math_to_tex(primary_ans)}$）。",
        "handwriting_samples": [],
        "mcq_steps": mcq_steps,
        "variant": variant_obj,
    }


class BKTEngine:
    """结合 ABCD 错选次数、手写草稿动笔度与变式/测试结果的贝叶斯知识追踪（BKT）引擎"""

    P_TRANSIT = 0.16
    P_SLIP = 0.10
    P_GUESS = 0.25  # ABCD 四选一自然猜测概率为 0.25！

    @classmethod
    def update_mastery(
        cls,
        prior: float,
        is_correct: bool,
        wrong_option_clicks: int = 0,
        is_variant_check: bool = False,
        is_exam_mode: bool = False,
    ) -> Tuple[float, str]:
        prior = max(0.05, min(0.98, prior))

        if is_correct:
            if is_exam_mode or is_variant_check:
                eff_weight = 1.0
            elif wrong_option_clicks == 0:
                eff_weight = 0.92  # 一遍全选对
            elif wrong_option_clicks == 1:
                eff_weight = 0.60  # 点错 1 次经启发纠正
            elif wrong_option_clicks == 2:
                eff_weight = 0.35
            else:
                eff_weight = 0.12  # 多次试错才过，必须靠变式题加分

            p_obs_known = 1.0 - cls.P_SLIP
            p_obs_unknown = cls.P_GUESS
            posterior_full = (prior * p_obs_known) / (
                prior * p_obs_known + (1 - prior) * p_obs_unknown
            )
            posterior = prior + eff_weight * (posterior_full - prior)
            next_p = posterior + (1 - posterior) * (cls.P_TRANSIT * eff_weight)
            tag = (
                "限时测试独立选对"
                if is_exam_mode
                else "变式 ABCD 一次选对（真掌握）"
                if is_variant_check
                else f"苏格拉底引导通关（中途错选 {wrong_option_clicks} 次）"
            )
        else:
            p_obs_known = cls.P_SLIP
            p_obs_unknown = 1.0 - cls.P_GUESS
            posterior = (prior * p_obs_known) / (
                prior * p_obs_known + (1 - prior) * p_obs_unknown
            )
            if is_variant_check or is_exam_mode:
                next_p = max(0.14, posterior * 0.85)
                tag = "限时测试选错失分" if is_exam_mode else "变式题选错（伪掌握预警！）"
            else:
                next_p = max(0.12, posterior + (1 - posterior) * 0.03)
                tag = "选项错误（暴露错因）"

        return round(max(0.08, min(0.99, next_p)), 2), tag
