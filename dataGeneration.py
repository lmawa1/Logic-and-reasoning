"""
generate_benchmark.py
=====================
Generates the benchmark dataset used to evaluate the baseline and improved
FOL provers in this assignment.

Running this script produces benchmark_formulas.txt — 1000 first-order logic
formulae divided into four difficulty tiers:

    Easy        (1  – 300)   300 formulae
    Medium      (301 – 600)   300 formulae
    Hard        (601 – 900)   300 formulae
    Impossible  (901 – 1000)  100 formulae   (unprovable — prover should return False)

Usage
-----
    python generate_benchmark.py
    python generate_benchmark.py --output my_dataset.txt

Output
------
    benchmark_formulas.txt  (default) — one formula per non-comment line.
    Lines beginning with # are treated as comments and are ignored by the
    parser in main.py.

Syntax conventions (matching the course parser)
------------------------------------------------
    ~       negation
    ∧       conjunction
    ∨       disjunction
    ->      implication
    ∀x.     universal quantifier
    ∃x.     existential quantifier
    Variables  : x, y, z          (parsed as Var)
    Constants  : a, b, c, c0, c1  (parsed as Const)
    Predicates : P, Q, R, S, T    (uppercase, arity 0–2)

Design rationale for each difficulty tier
------------------------------------------
EASY
    Targets propositional-style reasoning: identity, modus ponens, single
    connectives, basic negation, and trivial quantifier instantiations.
    Every formula is provable in one to three rule applications.  These
    stress-test the parser and the closing/identity rules rather than
    deep search.

MEDIUM
    Requires multi-step propositional reasoning (hypothetical syllogism,
    distribution, De Morgan) and light quantifier interaction (monotonicity
    of ∀/∃, prenex-style moves, contrapositive chains).  Typically needs
    five to fifteen rule applications.

HARD
    Combines nested quantifiers (∀x. ∀y., ∀x. ∃y.) with deep propositional
    nesting, four-step chain reasoning, classical tautologies (Peirce's law,
    constructive dilemma), and complex ∀/∃ interactions.  Designed to
    expose loops in naïve provers and benefit from the visited-state
    optimisation in prove_improved.

IMPOSSIBLE
    Semantically invalid formulae chosen to avoid false positives:
      • Affirming the consequent  — ((P→Q) ∧ Q) → P
      • Denying the antecedent    — ((P→Q) ∧ ¬P) → ¬Q
      • Unrelated predicate jump  — P(a) → Q(a)   with no connecting axiom
      • Invalid quantifier moves  — (∃x. P(x)) → P(a)
      • Syntactic contradictions  — P(a) ∧ ¬P(a)
    The prover must return False for all of these.  They are included so
    that the evaluation reports both proved/total and correctly-rejected/total.
"""

import argparse
from pathlib import Path


# ---------------------------------------------------------------------------
# Helpers
# ---------------------------------------------------------------------------

PREDS = ["P(a)", "Q(a)", "R(a)", "S(b)", "T(b)",
         "P(b)", "Q(b)", "R(b)", "S(a)", "T(a)"]


def _p(i: int, offset: int = 0) -> str:
    """Pick a predicate atom by index to keep generated formulas varied."""
    return PREDS[(i + offset) % len(PREDS)]


def section(title: str) -> list[str]:
    bar = "=" * 60
    return ["", f"# {bar}", f"# {title}", f"# {bar}", ""]


# ---------------------------------------------------------------------------
# EASY (300)
# ---------------------------------------------------------------------------

def build_easy() -> list[str]:
    lines: list[str] = section("EASY (1–300)")

    # 1. Identity: A -> A  (30)
    lines.append("# --- Identity ---")
    for p in PREDS:
        lines.append(f"{p} -> {p}")
    for p in PREDS:
        lines.append(f"~{p} -> ~{p}")
    for p in PREDS:
        lines.append(f"({p} ∧ {p}) -> {p}")

    # 2. Simple projection and weakening (40)
    lines.append("# --- Projection / weakening ---")
    triples = [
        ("P(a)", "Q(a)", "R(a)"), ("P(b)", "Q(b)", "R(b)"),
        ("S(a)", "T(a)", "P(a)"), ("Q(b)", "R(b)", "S(b)"),
    ]
    for A, B, C in triples:
        lines += [
            f"({A} ∧ {B}) -> {A}",
            f"({A} ∧ {B}) -> {B}",
            f"{A} -> ({A} ∨ {B})",
            f"{A} -> ({B} ∨ {A})",
            f"({A} ∧ {B}) -> ({A} ∨ {C})",
            f"({A} ∨ {B}) -> ({B} ∨ {A})",
            f"({A} ∧ {B}) -> ({B} ∧ {A})",
            f"({A} ∧ ({B} ∧ {C})) -> {B}",
            f"({A} ∧ ({B} ∧ {C})) -> {C}",
            f"(({A} ∧ {B}) ∧ {C}) -> {A}",
        ]

    # 3. Double negation (30)
    lines.append("# --- Double negation ---")
    for p in ["P(a)", "Q(b)", "R(a)", "S(b)", "T(a)"]:
        lines += [
            f"{p} -> ~~{p}",
            f"~~{p} -> {p}",
            f"~{p} -> ~{p}",
            f"({p} ∧ ~{p}) -> Q(b)",
            f"({p} ∧ ~{p}) -> ~Q(b)",
            f"({p} ∧ ~{p}) -> R(a)",
        ]

    # 4. Modus ponens (30)
    lines.append("# --- Modus ponens ---")
    mp_pairs = [
        ("P(a)", "Q(a)"), ("Q(b)", "R(b)"), ("R(a)", "S(a)"),
        ("S(b)", "T(b)"), ("T(a)", "P(a)"), ("P(b)", "R(b)"),
    ]
    for A, B in mp_pairs:
        lines += [
            f"((P(a) -> {B}) ∧ P(a)) -> {B}",
            f"(({A} -> {B}) ∧ {A}) -> {B}",
            f"(({A} -> {B}) ∧ {A}) -> ({B} ∨ R(a))",
            f"(({A} -> {B}) ∧ {A}) -> ({B} ∨ ~{A})",
            f"({A} ∧ ({A} -> {B})) -> {B}",
        ]

    # 5. Simple quantifiers (40)
    lines.append("# --- Simple quantifiers ---")
    lines += [
        "(∀x. P(x)) -> P(a)",
        "(∀x. P(x)) -> P(b)",
        "(∀x. P(x)) -> P(c0)",
        "(∀x. Q(x)) -> Q(a)",
        "(∀x. Q(x)) -> Q(b)",
        "P(a) -> ∃x. P(x)",
        "P(b) -> ∃x. P(x)",
        "Q(a) -> ∃x. Q(x)",
        "Q(b) -> ∃x. Q(x)",
        "R(a) -> ∃x. R(x)",
        "(∀x. P(x)) -> ∃x. P(x)",
        "(∀x. Q(x)) -> ∃x. Q(x)",
        "∀x. (P(x) -> P(x))",
        "(∀x. (P(x) ∧ Q(x))) -> ∀x. P(x)",
        "(∀x. (P(x) ∧ Q(x))) -> ∀x. Q(x)",
        "(∀x. P(x)) -> (∀x. P(x))",
        "(∃x. P(x)) -> (∃x. P(x))",
        "(∀x. (P(x) -> Q(x))) -> (∀x. (P(x) -> Q(x)))",
        "(∀x. P(x)) -> (P(a) ∨ Q(b))",
        "(∀x. P(x)) -> (P(b) ∨ Q(a))",
        "(P(a) ∧ ∀x. Q(x)) -> Q(a)",
        "(P(a) ∧ ∀x. Q(x)) -> Q(b)",
        "(P(a) ∧ ∀x. Q(x)) -> (P(a) ∧ Q(b))",
        "∀x. (P(x) -> P(x))",
        "∀x. (P(x) ∨ ~P(x))",
        "∀x. (Q(x) ∨ ~Q(x))",
        "(∀x. P(x)) -> (P(a) ∧ P(a))",
        "(P(a) ∧ Q(b)) -> ∃x. P(x)",
        "(P(a) ∧ Q(b)) -> ∃x. Q(x)",
        "(P(a) ∨ P(b)) -> ∃x. P(x)",
        "(∀x. (P(x) ∧ Q(x))) -> (P(a) ∧ Q(a))",
        "(∀x. (P(x) ∧ Q(x))) -> (P(b) ∧ Q(b))",
        "(∀x. P(x) ∧ ∀x. Q(x)) -> P(a)",
        "(∀x. P(x) ∧ ∀x. Q(x)) -> Q(b)",
        "(∀x. P(x)) -> (∃x. P(x) ∨ Q(a))",
        "P(c0) -> ∃x. P(x)",
        "(∀x. R(x)) -> R(a)",
        "(∀x. S(x)) -> S(b)",
        "(∀x. T(x)) -> T(a)",
        "(∀x. (P(x) -> P(x))) -> (P(a) -> P(a))",
    ]

    # 6. Disjunctive syllogism (20)
    lines.append("# --- Disjunctive syllogism ---")
    for A, B in [("P(a)", "Q(a)"), ("P(b)", "Q(b)"),
                 ("R(a)", "S(a)"), ("Q(b)", "T(b)")]:
        lines += [
            f"(({A} ∨ {B}) ∧ ~{A}) -> {B}",
            f"(({A} ∨ {B}) ∧ ~{B}) -> {A}",
            f"(~{A} ∧ ({A} ∨ {B})) -> {B}",
            f"(~{B} ∧ ({A} ∨ {B})) -> {A}",
            f"({A} ∨ {B}) -> ({B} ∨ {A})",
        ]

    # 7. Misc / Schönfinkel combinators expressed as FOL (30)
    lines.append("# --- K combinator / weakening ---")
    for i in range(30):
        A, B = _p(i), _p(i, 3)
        lines.append(f"({A} -> ({B} -> {A}))")

    # Deduplicate, trim to 300
    seen: set[str] = set()
    result: list[str] = []
    for l in lines:
        if l.startswith("#") or not l.strip():
            result.append(l)
        elif l not in seen:
            seen.add(l)
            result.append(l)

    formulas = [l for l in result if l.strip() and not l.startswith("#")]
    # If over 300 trim; if under 300 pad
    while len(formulas) < 300:
        i = len(formulas)
        A, B = _p(i), _p(i, 5)
        extra = f"({A} ∧ ({A} -> {B})) -> ({B} ∨ {A})"
        if extra not in seen:
            seen.add(extra)
            formulas.append(extra)
            result.append(extra)
    formulas = formulas[:300]

    # Rebuild with only the first 300 formulas in order
    out: list[str] = []
    count = 0
    for l in result:
        if l.startswith("#") or not l.strip():
            out.append(l)
        else:
            if count < 300:
                out.append(l)
                count += 1
    return out


# ---------------------------------------------------------------------------
# MEDIUM (300)
# ---------------------------------------------------------------------------

def build_medium() -> list[str]:
    lines: list[str] = section("MEDIUM (301–600)")

    # 1. Hypothetical syllogism (24)
    lines.append("# --- Hypothetical syllogism ---")
    hs = [
        ("P(a)", "Q(a)", "R(a)"), ("Q(b)", "R(b)", "S(b)"),
        ("P(a)", "S(a)", "T(a)"), ("Q(a)", "T(a)", "P(b)"),
        ("R(b)", "S(a)", "T(b)"), ("P(b)", "Q(a)", "S(b)"),
    ]
    for A, B, C in hs:
        lines += [
            f"((({A} -> {B}) ∧ ({B} -> {C})) -> ({A} -> {C}))",
            f"((({A} -> {B}) ∧ ({B} -> {C}) ∧ {A}) -> {C})",
            f"((({A} -> {B}) ∧ ({B} -> {C})) -> (~{C} -> ~{A}))",
            f"((({A} -> {B}) ∧ ({B} -> {C}) ∧ ({C} -> {A})) -> ({A} -> {A}))",
        ]

    # 2. Distribution (20)
    lines.append("# --- Distribution ---")
    for A, B, C in [("P(a)", "Q(a)", "R(a)"), ("P(b)", "Q(b)", "R(b)"),
                    ("S(a)", "T(a)", "P(a)"), ("Q(b)", "R(b)", "S(b)"),
                    ("T(a)", "P(b)", "Q(a)")]:
        lines += [
            f"({A} ∧ ({B} ∨ {C})) -> (({A} ∧ {B}) ∨ ({A} ∧ {C}))",
            f"(({A} ∧ {B}) ∨ ({A} ∧ {C})) -> ({A} ∧ ({B} ∨ {C}))",
            f"({A} ∨ ({B} ∧ {C})) -> (({A} ∨ {B}) ∧ ({A} ∨ {C}))",
            f"(({A} ∨ {B}) ∧ ({A} ∨ {C})) -> ({A} ∨ ({B} ∧ {C}))",
        ]

    # 3. De Morgan (32)
    lines.append("# --- De Morgan ---")
    for A, B in [("P(a)", "Q(a)"), ("P(b)", "Q(b)"), ("R(a)", "S(a)"),
                 ("S(b)", "T(b)"), ("T(a)", "P(b)"), ("Q(b)", "R(b)"),
                 ("P(a)", "T(a)"), ("Q(a)", "S(b)")]:
        lines += [
            f"~({A} ∧ {B}) -> (~{A} ∨ ~{B})",
            f"(~{A} ∨ ~{B}) -> ~({A} ∧ {B})",
            f"~({A} ∨ {B}) -> (~{A} ∧ ~{B})",
            f"(~{A} ∧ ~{B}) -> ~({A} ∨ {B})",
        ]

    # 4. Quantifier reasoning (28)
    lines.append("# --- Quantifier reasoning ---")
    lines += [
        "(∀x. P(x)) -> (P(a) ∧ P(b))",
        "(∀x. (P(x) ∧ Q(x))) -> (∃x. P(x) ∧ ∃x. Q(x))",
        "(∀x. P(x) ∧ ∀x. Q(x)) -> ∀x. (P(x) ∧ Q(x))",
        "(∀x. (P(x) -> Q(x)) ∧ ∀x. P(x)) -> ∀x. Q(x)",
        "(∀x. (P(x) -> Q(x)) ∧ ∃x. P(x)) -> ∃x. Q(x)",
        "(∀x. (P(x) -> Q(x)) ∧ ∀x. (Q(x) -> R(x))) -> ∀x. (P(x) -> R(x))",
        "(∀x. (P(x) -> Q(x)) ∧ ∀x. (Q(x) -> R(x)) ∧ P(a)) -> R(a)",
        "(∀x. (P(x) -> Q(x)) ∧ ~Q(a)) -> ~P(a)",
        "(∀x. (P(x) ∨ Q(x)) ∧ ∀x. ~P(x)) -> ∀x. Q(x)",
        "(∀x. (P(x) ∨ Q(x)) ∧ ~P(a)) -> Q(a)",
        "~∃x. P(x) -> ∀x. ~P(x)",
        "∀x. ~P(x) -> ~∃x. P(x)",
        "~∀x. P(x) -> ∃x. ~P(x)",
        "∃x. ~P(x) -> ~∀x. P(x)",
        "(∀x. P(x) -> ∀x. Q(x)) -> (∃x. P(x) -> ∃x. Q(x))",
        "(∀x. (P(x) -> Q(x)) ∧ ∀x. (P(x) -> R(x))) -> ∀x. (P(x) -> (Q(x) ∧ R(x)))",
        "(∀x. (P(x) -> Q(x))) -> (∀x. P(x) -> ∃x. Q(x))",
        "(P(a) -> ∀x. Q(x)) -> ∀x. (P(a) -> Q(x))",
        "∀x. (P(a) -> Q(x)) -> (P(a) -> ∀x. Q(x))",
        "(∃x. P(x) -> Q(a)) -> ∀x. (P(x) -> Q(a))",
        "∀x. (P(x) -> Q(a)) -> (∃x. P(x) -> Q(a))",
        "(∀x. P(x) ∨ ∀x. Q(x)) -> ∀x. (P(x) ∨ Q(x))",
        "∃x. (P(x) ∧ Q(x)) -> (∃x. P(x) ∧ ∃x. Q(x))",
        "(∀x. (P(x) -> Q(x)) ∧ ∀x. ~Q(x)) -> ∀x. ~P(x)",
        "∀x. (P(x) ∨ ~P(x))",
        "(∀x. (P(x) -> Q(x)) ∧ ~∃x. Q(x)) -> ~∃x. P(x)",
        "(∀x. (P(x) ∨ Q(x)) ∧ ∀x. (~P(x) ∨ R(x))) -> ∀x. (Q(x) ∨ R(x))",
        "(∃x. (P(x) ∧ ~Q(x))) -> ~∀x. (P(x) -> Q(x))",
    ]

    # 5. Biconditional-like (24)
    lines.append("# --- Biconditional-like ---")
    for A, B in [("P(a)", "Q(a)"), ("P(b)", "Q(b)"), ("R(a)", "S(a)"),
                 ("Q(b)", "T(b)"), ("T(a)", "P(b)"), ("S(a)", "R(b)")]:
        lines += [
            f"(({A} -> {B}) ∧ ({B} -> {A})) -> (({A} -> {B}) ∧ ({B} -> {A}))",
            f"(({A} -> {B}) ∧ ({B} -> {A}) ∧ {A}) -> {B}",
            f"(({A} -> {B}) ∧ ({B} -> {A}) ∧ ~{A}) -> ~{B}",
            f"(({A} -> {B}) ∧ ({B} -> {A})) -> ({B} -> {A})",
        ]

    # 6. Three-variable propositional (20)
    lines.append("# --- Three-variable propositional ---")
    for A, B, C in [("P(a)", "Q(a)", "R(a)"), ("P(b)", "Q(b)", "R(b)"),
                    ("S(a)", "T(a)", "P(a)"), ("Q(b)", "R(b)", "T(b)"),
                    ("T(a)", "P(b)", "S(a)")]:
        lines += [
            f"(({A} ∨ {B}) ∧ ({A} ∨ {C})) -> ({A} ∨ ({B} ∧ {C}))",
            f"(({A} -> {C}) ∧ ({B} -> {C}) ∧ ({A} ∨ {B})) -> {C}",
            f"(({A} -> {B}) ∧ ({A} -> {C})) -> ({A} -> ({B} ∧ {C}))",
            f"({A} -> ({B} ∧ {C})) -> (({A} -> {B}) ∧ ({A} -> {C}))",
        ]

    # 7. Misc fill (pad to 300)
    lines.append("# --- Misc medium ---")
    misc = [
        "((P(a) -> Q(a)) ∧ (R(a) -> S(a)) ∧ (P(a) ∨ R(a))) -> (Q(a) ∨ S(a))",
        "((P(a) -> Q(a)) ∧ (R(a) -> S(a)) ∧ (~Q(a) ∨ ~S(a))) -> (~P(a) ∨ ~R(a))",
        "((P(a) -> Q(a)) ∧ (R(b) -> S(b)) ∧ P(a) ∧ R(b)) -> (Q(a) ∧ S(b))",
        "(∀x. (P(x) -> (Q(x) ∧ R(x)))) -> (∀x. P(x) -> ∀x. Q(x))",
        "(∀x. (P(x) -> (Q(x) ∧ R(x)))) -> (∀x. P(x) -> ∀x. R(x))",
        "(∀x. (P(x) ∨ Q(x)) ∧ ~P(a) ∧ ~P(b)) -> (Q(a) ∧ Q(b))",
        "(∀x. (P(x) -> Q(x)) ∧ (P(a) ∧ P(b))) -> (Q(a) ∧ Q(b))",
        "(∀x. (P(x) -> Q(x)) ∧ (~Q(a) ∧ ~Q(b))) -> (~P(a) ∧ ~P(b))",
        "((∀x. P(x)) -> R(a)) -> (P(a) -> R(a))",
        "((P(a) -> Q(b)) ∧ (Q(b) -> R(a)) ∧ (R(a) -> S(b))) -> (P(a) -> S(b))",
        "((P(a) -> Q(a)) ∧ (Q(a) -> R(a)) ∧ (R(a) -> S(a)) ∧ P(a)) -> S(a)",
        "(~P(a) ∨ Q(a)) ∧ (~Q(a) ∨ R(a)) -> (~P(a) ∨ R(a))",
        "((P(a) ∨ Q(a)) ∧ (~P(a) ∨ R(a)) ∧ (~Q(a) ∨ R(a))) -> R(a)",
        "(P(a) -> (Q(a) -> R(a))) -> (Q(a) -> (P(a) -> R(a)))",
        "((P(a) -> Q(a)) ∧ ~Q(a)) -> ~P(a)",
        "((P(a) ∨ Q(a)) ∧ (P(a) -> R(a)) ∧ (Q(a) -> S(a))) -> (R(a) ∨ S(a))",
        "((P(a) ∧ Q(a)) -> R(a)) -> (P(a) -> (Q(a) -> R(a)))",
        "(P(a) -> (Q(a) -> R(a))) -> ((P(a) ∧ Q(a)) -> R(a))",
        "((P(a) ∨ ~P(a)) -> Q(b)) -> Q(b)",
        "(P(a) -> Q(a)) -> ((P(a) ∧ R(a)) -> (Q(a) ∧ R(a)))",
        "(P(a) -> Q(a)) -> ((P(a) ∨ R(a)) -> (Q(a) ∨ R(a)))",
        "(P(a) -> Q(a)) -> ((R(a) -> P(a)) -> (R(a) -> Q(a)))",
        "(∀x. (P(x) -> Q(x))) -> ((∀x. P(x)) -> (∀x. Q(x)))",
        "(∀x. (P(x) ∧ Q(x))) -> ((∀x. P(x)) ∧ (∀x. Q(x)))",
        "((∀x. P(x)) ∧ (∀x. Q(x))) -> ∀x. (P(x) ∧ Q(x))",
        "(∃x. (P(x) ∨ Q(x))) -> (∃x. P(x) ∨ ∃x. Q(x))",
        "(∃x. P(x) ∨ ∃x. Q(x)) -> ∃x. (P(x) ∨ Q(x))",
        "(∀x. (P(x) -> Q(x)) ∧ ∀x. (Q(x) -> R(x))) -> ∀x. (P(x) -> R(x))",
        "(∀x. P(x) -> Q(a)) -> (∃x. P(x) -> Q(a))",
        "∀x. (P(x) ∧ Q(x) -> P(x) ∨ R(x))",
        "((∀x. P(x)) -> (∃x. P(x)))",
    ]
    lines += misc

    # Gather, deduplicate, pad to 300
    seen: set[str] = set()
    result: list[str] = []
    for l in lines:
        if l.startswith("#") or not l.strip():
            result.append(l)
        elif l not in seen:
            seen.add(l)
            result.append(l)

    formulas = [l for l in result if l.strip() and not l.startswith("#")]
    i = 0
    while len(formulas) < 300:
        A, B, C = _p(i), _p(i, 4), _p(i, 7)
        extra = f"(({A} -> {B}) ∧ ({B} -> {C})) -> ({A} -> {C})"
        if extra not in seen:
            seen.add(extra)
            formulas.append(extra)
            result.append(extra)
        i += 1
    formulas = formulas[:300]

    out: list[str] = []
    count = 0
    for l in result:
        if l.startswith("#") or not l.strip():
            out.append(l)
        else:
            if count < 300:
                out.append(l)
                count += 1
    return out


# ---------------------------------------------------------------------------
# HARD (300)
# ---------------------------------------------------------------------------

def build_hard() -> list[str]:
    lines: list[str] = section("HARD (601–900)")

    # 1. Nested quantifiers (20)
    lines.append("# --- Nested quantifiers ---")
    lines += [
        "(∀x. ∀y. (P(x) -> Q(y))) -> (P(a) -> Q(b))",
        "(∀x. ∀y. (P(x) -> Q(y))) -> (P(b) -> Q(a))",
        "(∀x. (P(x) -> ∀y. Q(y))) -> (P(a) -> Q(b))",
        "(∀x. (P(x) -> ∀y. Q(y))) -> (P(b) -> Q(a))",
        "(∀x. (P(x) -> ∀y. Q(y)) ∧ P(a)) -> ∀y. Q(y)",
        "(∀x. (P(x) -> ∀y. Q(y)) ∧ P(b)) -> Q(a)",
        "(∀x. (∃y. P(y) -> Q(x))) -> (∃y. P(y) -> ∀x. Q(x))",
        "(∃y. P(y) -> ∀x. Q(x)) -> ∀x. (∃y. P(y) -> Q(x))",
        "(∀x. ∀y. (P(x) ∧ Q(y) -> R(x))) -> (P(a) ∧ Q(b) -> R(a))",
        "(∀x. ∀y. (P(x) ∧ Q(y) -> R(y))) -> (P(a) ∧ Q(b) -> R(b))",
        "(∀x. (P(x) -> ∃y. Q(y)) ∧ P(a)) -> ∃y. Q(y)",
        "(∀x. (P(x) -> ∃y. Q(y)) ∧ ∀x. P(x)) -> ∃y. Q(y)",
        "(∀x. (P(x) ∨ Q(x)) ∧ ∀x. ~P(x)) -> ∃x. Q(x)",
        "(∀x. (P(x) -> Q(x)) ∧ ∀x. (Q(x) -> ~P(x))) -> ∀x. ~P(x)",
        "(∀x. (P(x) ∨ Q(x)) ∧ ∀x. (P(x) -> R(x)) ∧ ∀x. (Q(x) -> R(x))) -> ∀x. R(x)",
        "(∀x. ∀y. (P(x) ∧ P(y) -> Q(x))) -> (∀x. P(x) -> ∀x. Q(x))",
        "(∀x. (P(x) -> Q(x)) ∧ ∀x. (R(x) -> S(x)) ∧ ∀x. (P(x) ∨ R(x))) -> ∀x. (Q(x) ∨ S(x))",
        "(∀x. ∃y. (P(x) -> Q(y))) -> (∀x. P(x) -> ∃y. Q(y))",
        "(∀x. ∀y. (P(x) -> Q(y)) ∧ ∃x. P(x)) -> ∀y. Q(y)",
        "(∀x. ∀y. (P(x) -> Q(y)) ∧ P(a)) -> Q(b)",
    ]

    # 2. Deep propositional nesting (30)
    lines.append("# --- Deep propositional nesting ---")
    lines += [
        "((P(a) -> Q(a)) -> (Q(a) -> R(a))) -> (P(a) -> (Q(a) -> R(a)))",
        "((P(a) -> Q(a)) -> P(a)) -> ((P(a) -> Q(a)) -> Q(a))",
        "(P(a) -> (P(a) -> Q(a))) -> (P(a) -> Q(a))",
        "((P(a) -> Q(a)) -> (P(a) -> R(a))) -> (P(a) -> (Q(a) -> R(a)))",
        "((P(a) -> (Q(a) -> R(a))) ∧ (P(a) -> Q(a))) -> (P(a) -> R(a))",
        "(P(a) -> (Q(a) -> R(a))) -> ((P(a) -> Q(a)) -> (P(a) -> R(a)))",
        "((P(a) -> Q(a)) ∧ (P(a) -> (Q(a) -> R(a)))) -> (P(a) -> R(a))",
        "(((P(a) -> Q(a)) -> P(a)) -> P(a))",
        "((P(a) ∨ Q(a)) -> R(a)) -> ((P(a) -> R(a)) ∧ (Q(a) -> R(a)))",
        "((P(a) -> R(a)) ∧ (Q(a) -> R(a))) -> ((P(a) ∨ Q(a)) -> R(a))",
        "((P(a) ∧ Q(a)) -> R(a)) -> (P(a) -> (Q(a) -> R(a)))",
        "(P(a) -> (Q(a) -> R(a))) -> ((P(a) ∧ Q(a)) -> R(a))",
        "~(P(a) ∧ Q(a)) -> (~P(a) ∨ ~Q(a))",
        "(~P(a) ∨ ~Q(a)) -> ~(P(a) ∧ Q(a))",
        "~(P(a) ∨ Q(a)) -> (~P(a) ∧ ~Q(a))",
        "(~P(a) ∧ ~Q(a)) -> ~(P(a) ∨ Q(a))",
        "((P(a) -> Q(a)) ∧ (~P(a) -> Q(a))) -> Q(a)",
        "(Q(a) -> (P(a) ∧ ~P(a))) -> ~Q(a)",
        "P(a) ∨ ~P(a)",
        "~(P(a) ∧ ~P(a))",
        "((P(a) -> Q(a)) ∧ (Q(a) -> P(a)) ∧ P(a)) -> Q(a)",
        "((P(a) -> Q(a)) ∧ (Q(a) -> P(a)) ∧ ~P(a)) -> ~Q(a)",
        "(P(a) -> (Q(a) -> (R(a) -> S(a)))) -> (R(a) -> (Q(a) -> (P(a) -> S(a))))",
        "(P(a) -> (Q(a) -> (R(a) -> S(a)))) -> ((P(a) ∧ Q(a) ∧ R(a)) -> S(a))",
        "((P(a) ∧ Q(a) ∧ R(a)) -> S(a)) -> (P(a) -> (Q(a) -> (R(a) -> S(a))))",
        "(P(a) ∨ Q(a)) -> ((P(a) -> R(a)) -> (Q(a) ∨ R(a)))",
        "((P(a) -> Q(a)) ∧ (R(a) -> ~Q(a))) -> (P(a) -> ~R(a))",
        "((P(a) -> Q(a)) ∧ (R(a) -> ~Q(a)) ∧ P(a)) -> ~R(a)",
        "((P(a) ∨ Q(a)) ∧ (~P(a) ∨ ~Q(a))) -> (P(a) ∨ Q(a))",
        "(P(a) -> Q(a)) -> ((~P(a) -> Q(a)) -> Q(a))",
    ]

    # 3. Complex quantifier-propositional (20)
    lines.append("# --- Complex quantifier-propositional ---")
    lines += [
        "(∀x. (P(x) -> Q(x)) ∧ ∀x. (Q(x) -> R(x)) ∧ ∀x. (R(x) -> S(x)) ∧ P(a)) -> S(a)",
        "(∀x. (P(x) -> Q(x)) ∧ ∀x. (Q(x) -> R(x)) ∧ ∀x. (R(x) -> S(x)) ∧ ∀x. P(x)) -> S(b)",
        "(∀x. (P(x) ∨ Q(x)) ∧ ∀x. (~P(x) ∨ R(x)) ∧ ∀x. (~Q(x) ∨ R(x))) -> ∀x. R(x)",
        "(∀x. (P(x) ∨ Q(x)) ∧ ∀x. (~P(x) ∨ R(x)) ∧ ∀x. (~Q(x) ∨ S(x))) -> ∀x. (R(x) ∨ S(x))",
        "(∀x. (P(x) -> (Q(x) ∨ R(x))) ∧ ∀x. ~Q(x)) -> ∀x. (P(x) -> R(x))",
        "(∀x. (P(x) -> Q(x)) ∧ ∀x. (~Q(x) ∨ R(x)) ∧ ∃x. P(x)) -> ∃x. R(x)",
        "(∀x. (P(x) -> Q(x)) ∧ ∀x. (Q(x) -> R(x)) ∧ ~R(a)) -> ~P(a)",
        "(∀x. (P(x) -> Q(x)) ∧ ∀x. (R(x) -> Q(x)) ∧ ~Q(a)) -> (~P(a) ∧ ~R(a))",
        "(∀x. ∀y. (P(x) -> Q(y)) ∧ P(b)) -> Q(a)",
        "(∀x. (P(x) -> ∀y. (Q(y) -> R(x)))) -> ∀x. ∀y. (P(x) -> (Q(y) -> R(x)))",
        "∀x. ((P(x) -> Q(x)) -> (~~P(x) -> Q(x)))",
        "∀x. ((~~P(x) -> Q(x)) -> (P(x) -> Q(x)))",
        "(∀x. (P(x) ∨ Q(x)) ∧ ∀x. (P(x) -> R(x)) ∧ ∀x. ~R(x)) -> ∀x. Q(x)",
        "(∀x. (P(x) -> Q(x)) ∧ ∀x. (P(x) -> R(x)) ∧ ~(Q(a) ∨ R(a))) -> ~P(a)",
        "(∃x. (P(x) ∧ Q(x)) ∧ ∀x. (Q(x) -> R(x))) -> ∃x. (P(x) ∧ R(x))",
        "(∃x. (P(x) ∧ Q(x)) ∧ ∀x. (Q(x) -> R(x)) ∧ ∀x. (P(x) -> S(x))) -> ∃x. (S(x) ∧ R(x))",
        "(∀x. (P(x) ∨ Q(x)) ∧ ∀x. (P(x) -> R(x)) ∧ ∀x. (Q(x) -> S(x))) -> ∀x. (R(x) ∨ S(x))",
        "(∀x. (P(x) -> Q(x)) ∧ ∀x. (R(x) -> S(x)) ∧ ∀x. (P(x) ∧ R(x))) -> ∀x. (Q(x) ∧ S(x))",
        "(∀x. (P(x) -> Q(x)) ∧ ~∃x. Q(x)) -> ~∃x. P(x)",
        "(∀x. (P(x) ∧ Q(x) -> R(x)) ∧ ∀x. (P(x) ∧ S(x) -> ~R(x))) -> ∀x. (P(x) -> (Q(x) -> ~S(x)))",
    ]

    # 4. Classical tautologies (30)
    lines.append("# --- Classical tautologies ---")
    lines += [
        "((P(a) -> Q(a)) -> P(a)) -> P(a)",
        "(~P(a) -> P(a)) -> P(a)",
        "(P(a) -> ~P(a)) -> ~P(a)",
        "((P(a) -> Q(a)) ∧ (~P(a) -> Q(a))) -> Q(a)",
        "P(a) ∨ ~P(a)",
        "~(P(a) ∧ ~P(a))",
        "((P(a) ∨ Q(a)) ∧ ~P(a)) -> Q(a)",
        "((P(a) ∨ Q(a)) ∧ ~Q(a)) -> P(a)",
        "((P(a) -> Q(a)) ∧ ~Q(a)) -> ~P(a)",
        "((P(a) -> Q(b)) ∧ (P(a) -> ~Q(b))) -> ~P(a)",
        "(P(a) -> Q(a)) ∨ (Q(a) -> P(a))",
        "((P(a) -> Q(a)) ∧ (P(a) -> R(a))) -> (P(a) -> (Q(a) ∧ R(a)))",
        "(P(a) -> (Q(a) ∧ R(a))) -> ((P(a) -> Q(a)) ∧ (P(a) -> R(a)))",
        "(~P(a) ∧ ~Q(a)) -> ~(P(a) ∨ Q(a))",
        "~(P(a) ∨ Q(a)) -> ~P(a)",
        "~(P(a) ∨ Q(a)) -> ~Q(a)",
        "~(P(a) ∧ Q(a)) -> (~P(a) ∨ ~Q(a))",
        "(P(a) ∧ (Q(a) ∨ R(a))) -> ((P(a) ∧ Q(a)) ∨ (P(a) ∧ R(a)))",
        "((P(a) ∧ Q(a)) ∨ (P(a) ∧ R(a))) -> (P(a) ∧ (Q(a) ∨ R(a)))",
        "(P(a) ∨ (Q(a) ∧ R(a))) -> ((P(a) ∨ Q(a)) ∧ (P(a) ∨ R(a)))",
        "((P(a) ∨ Q(a)) ∧ (P(a) ∨ R(a))) -> (P(a) ∨ (Q(a) ∧ R(a)))",
        "((P(a) ∨ Q(a)) ∧ (P(a) ∨ ~Q(a))) -> P(a)",
        "((P(a) -> Q(a)) ∧ (R(a) -> S(a)) ∧ (P(a) ∧ R(a))) -> (Q(a) ∧ S(a))",
        "((P(a) -> Q(a)) ∧ (R(a) -> S(a)) ∧ (~Q(a) ∧ ~S(a))) -> (~P(a) ∧ ~R(a))",
        "((P(a) -> Q(a)) ∧ (R(a) -> S(a)) ∧ (~Q(a) ∨ ~S(a))) -> (~P(a) ∨ ~R(a))",
        "((P(a) -> Q(a)) ∧ (R(a) -> S(a)) ∧ (P(a) ∨ R(a))) -> (Q(a) ∨ S(a))",
        "((P(a) -> Q(b)) ∧ (Q(b) -> R(a)) ∧ (R(a) -> S(b)) ∧ P(a)) -> S(b)",
        "(P(a) -> Q(a)) -> ((~P(a) -> Q(a)) -> Q(a))",
        "((P(a) -> Q(a)) ∧ (Q(a) -> R(a)) ∧ (R(a) -> S(a)) ∧ P(a)) -> S(a)",
        "((P(a) -> R(a)) ∧ (Q(a) -> R(a))) -> ((P(a) ∨ Q(a)) -> R(a))",
    ]

    # Deduplicate, pad to 300
    seen: set[str] = set()
    result: list[str] = []
    for l in lines:
        if l.startswith("#") or not l.strip():
            result.append(l)
        elif l not in seen:
            seen.add(l)
            result.append(l)

    formulas = [l for l in result if l.strip() and not l.startswith("#")]
    i = 0
    while len(formulas) < 300:
        A, B, C, D = _p(i), _p(i, 3), _p(i, 6), _p(i, 9)
        extra = f"((({A} -> {B}) ∧ ({B} -> {C}) ∧ ({C} -> {D})) -> ({A} -> {D}))"
        if extra not in seen:
            seen.add(extra)
            formulas.append(extra)
            result.append(extra)
        i += 1
    formulas = formulas[:300]

    out: list[str] = []
    count = 0
    for l in result:
        if l.startswith("#") or not l.strip():
            out.append(l)
        else:
            if count < 300:
                out.append(l)
                count += 1
    return out


# ---------------------------------------------------------------------------
# IMPOSSIBLE (100) — genuinely invalid / unprovable
# ---------------------------------------------------------------------------

def build_impossible() -> list[str]:
    lines: list[str] = section("IMPOSSIBLE/UNPROVABLE (901–1000)")
    lines.append("# These are NOT valid FOL tautologies.")
    lines.append("# A correct prover must return False for all of them.")
    lines.append("# Categories: affirming the consequent, denying the antecedent,")
    lines.append("# unrelated predicate jumps, invalid quantifier moves, contradictions.")
    lines.append("")

    raw = [
        # Unrelated predicate jumps
        "P(a) -> Q(a)", "Q(a) -> P(a)", "P(a) -> Q(b)", "Q(b) -> P(a)",
        "P(a) -> R(b)", "R(b) -> Q(a)", "P(a) -> P(b)", "Q(a) -> Q(b)",
        "R(a) -> R(b)", "S(a) -> S(b)", "T(a) -> T(b)",
        # Unsupported negation-flip
        "~P(a) -> P(a)", "P(a) -> ~P(a)",
        # Bare existentials (no witness provided)
        "∃x. P(x)", "∃x. Q(x)", "∃x. (P(x) ∧ Q(x))",
        # Invalid universal conclusions
        "∀x. (P(x) -> Q(x))", "∀x. P(x)", "∀x. Q(x)",
        # Affirming the consequent
        "((P(a) -> Q(a)) ∧ Q(a)) -> P(a)",
        "((P(b) -> Q(b)) ∧ Q(b)) -> P(b)",
        "((R(a) -> S(a)) ∧ S(a)) -> R(a)",
        "((P(a) -> Q(b)) ∧ Q(b)) -> P(a)",
        "((Q(a) -> R(a)) ∧ R(a)) -> Q(a)",
        "((S(b) -> T(b)) ∧ T(b)) -> S(b)",
        # Denying the antecedent
        "((P(a) -> Q(a)) ∧ ~P(a)) -> ~Q(a)",
        "((P(b) -> Q(b)) ∧ ~P(b)) -> ~Q(b)",
        "((R(a) -> S(a)) ∧ ~R(a)) -> ~S(a)",
        "((P(a) -> Q(b)) ∧ ~P(a)) -> ~Q(b)",
        "((Q(a) -> R(a)) ∧ ~Q(a)) -> ~R(a)",
        "((S(b) -> T(b)) ∧ ~S(b)) -> ~T(b)",
        # Invalid quantifier moves
        "(∃x. P(x)) -> P(a)",
        "(∃x. P(x)) -> P(b)",
        "(∃x. P(x)) -> ∀x. P(x)",
        "(∀x. P(x)) -> (∀x. Q(x))",
        "∀x. (Q(x) -> P(x))",
        "(∃x. P(x)) -> (∃x. Q(x))",
        "(∀x. P(x)) -> (∀x. (P(x) ∧ Q(x)))",
        "∃x. ∀y. (P(x) -> Q(y))",
        "∀x. ∃y. (P(y) -> Q(x))",
        "∀x. (P(x) -> Q(x)) -> ∀x. (Q(x) -> P(x))",
        "(∀x. P(x) -> ∀x. Q(x)) -> ∀x. (P(x) -> Q(x))",
        "∀x. (P(x) ∨ Q(x)) -> (∀x. P(x) ∧ ∀x. Q(x))",
        # Unrelated multi-predicate jumps
        "(P(a) ∧ Q(b)) -> R(a)",
        "(P(a) ∨ Q(b)) -> R(a)",
        "(P(a) -> Q(a)) -> R(b)",
        "~P(a) -> Q(b)",
        "P(a) -> ~Q(b)",
        "(P(a) ∧ Q(a)) -> (P(b) ∧ Q(b))",
        "(P(a) ∨ Q(a)) -> (P(b) ∨ Q(b))",
        # Contradictions as conclusions
        "P(a) ∧ ~P(a)",
        "P(a) ∧ Q(a) ∧ ~P(a)",
        "∀x. (P(x) ∧ ~P(x))",
        "∃x. (P(x) ∧ ~P(x))",
        "~(P(a) ∨ ~P(a))",
        "~∀x. (P(x) ∨ ~P(x))",
        "~∀x. (P(x) -> P(x))",
        # Bare unsupported disjunctions
        "P(a) ∨ Q(a)", "P(b) ∨ Q(b)", "P(a) ∨ ~Q(a)", "~P(a) ∨ Q(a)",
        # Implication reversals
        "(P(a) -> Q(a)) -> (Q(a) -> P(a))",
        "(P(a) ∨ Q(a)) -> (P(a) ∧ Q(a))",
        "(P(a) -> Q(a)) -> P(a)",
        "(P(a) -> Q(a)) -> Q(a)",
        "~(P(a) -> Q(a)) -> P(a)",
        "(P(a) -> Q(a)) -> (~P(a) -> Q(a))",
        "(P(a) -> Q(a)) -> (P(a) -> ~Q(a))",
        "(P(a) ∨ Q(a)) -> (P(a) ∧ ~Q(a))",
        "((P(a) -> Q(a)) -> P(a)) -> Q(a)",
        # Misc invalid
        "~(P(a) -> Q(a))",
        "P(a) -> (Q(a) -> P(b))",
        "P(a) -> (Q(a) ∧ R(b) ∧ S(a) ∧ T(b))",
        "∀x. (P(x) -> Q(x)) -> Q(a)",
        "∀x. (P(x) -> Q(x)) -> P(a)",
        "∃x. (P(x) ∧ Q(x) ∧ R(x) ∧ S(x))",
        "(P(a) -> Q(a)) -> ~P(a)",
        "(P(a) -> Q(a)) -> ~Q(a) -> P(a)",
        "∀x. (P(x) -> Q(x)) -> (Q(a) -> P(a))",
        "~P(a) ∧ ~Q(a)",
        "(∃x. P(x)) -> P(a) ∧ P(b)",
        "∃x. P(x) -> ∃x. Q(x) -> R(a)",
        "(∀x. P(x) -> ∃x. Q(x)) -> ∀x. (P(x) -> Q(x))",
        "(P(a) ∨ Q(a)) -> (P(a) -> ~Q(a))",
        "((P(a) -> Q(a)) ∧ (Q(a) -> P(a))) -> P(a)",
        "((P(a) -> Q(a)) ∧ (Q(a) -> P(a))) -> Q(a)",
        "∀x. P(x) ∧ Q(a) -> ∀x. Q(x)",
        "∃x. (P(x) -> ∀y. Q(y)) -> ∃x. Q(x) -> P(a)",
    ]

    # Deduplicate, take exactly 100
    seen: set[str] = set()
    formulas: list[str] = []
    for f in raw:
        if f not in seen:
            seen.add(f)
            formulas.append(f)
    formulas = formulas[:100]
    lines += formulas
    return lines


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------

def generate(output_path: str) -> None:
    header = [
        "# ============================================================",
        "# 3806ICT Benchmark Dataset — 1000 FOL Formulae",
        "# Generated by: generate_benchmark.py",
        "#",
        "# Distribution:",
        "#   Easy        (1  – 300)  : 300 formulae — identity, modus ponens,",
        "#                             single connectives, trivial quantifiers",
        "#   Medium      (301 – 600) : 300 formulae — hypothetical syllogism,",
        "#                             distribution, De Morgan, quantifier chains",
        "#   Hard        (601 – 900) : 300 formulae — nested quantifiers, Peirce's",
        "#                             law, 4-step chains, classical tautologies",
        "#   Impossible  (901 –1000) : 100 formulae — unprovable; prover must",
        "#                             return False (affirming consequent, etc.)",
        "#",
        "# Syntax:",
        "#   ~       negation",
        "#   ∧       conjunction",
        "#   ∨       disjunction",
        "#   ->      implication (right-associative)",
        "#   ∀x.     universal quantifier",
        "#   ∃x.     existential quantifier",
        "#   Variables  : x, y, z  (parsed as Var)",
        "#   Constants  : a, b, c, c0, c1  (parsed as Const)",
        "#   Predicates : P, Q, R, S, T  (uppercase)",
        "#",
        "# Comment lines (starting with #) are ignored by the parser.",
        "# ============================================================",
        "",
    ]

    easy  = build_easy()
    med   = build_medium()
    hard  = build_hard()
    imp   = build_impossible()

    all_lines = header + easy + med + hard + imp

    # Sanity check counts
    def count_formulas(block: list[str]) -> int:
        return sum(1 for l in block if l.strip() and not l.strip().startswith("#"))

    e, m, h, i = (count_formulas(b) for b in (easy, med, hard, imp))
    assert e == 300, f"Easy count wrong: {e}"
    assert m == 300, f"Medium count wrong: {m}"
    assert h == 300, f"Hard count wrong: {h}"
    assert i == 100, f"Impossible count wrong: {i}"

    Path(output_path).write_text("\n".join(all_lines) + "\n", encoding="utf-8")
    print(f"Written {e + m + h + i} formulae to '{output_path}'")
    print(f"  Easy: {e}  Medium: {m}  Hard: {h}  Impossible: {i}")


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--output", default="benchmark_formulas.txt",
                    help="Output file path (default: benchmark_formulas.txt)")
    args = ap.parse_args()
    generate(args.output)