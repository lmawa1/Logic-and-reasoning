#Data structure for automated reasoning and FOL parser
"""
Implementations:
1. Abstract Syntax Tree
2. Tokenizer
3. Recursive descent parser
4. Sequent representation
5. File input support
"""
from __future__ import annotations
from dataclasses import dataclass
import time
from typing import List, Tuple, Optional
import sys
try:
    sys.stdout.reconfigure(encoding="utf-8")
except AttributeError:
    pass

# ============================================================
# TERM HIERARCHY
# ============================================================
@dataclass(frozen=True)
class Term:
    pass

@dataclass(frozen=True)
class Var(Term):
    name: str
    def __str__(self) -> str:
        return self.name

@dataclass(frozen=True)
class Const(Term):
    name: str
    def __str__(self) -> str:
        return self.name

@dataclass(frozen=True)
class Func(Term):
    name: str
    args: Tuple[Term, ...]
    def __str__(self) -> str:
        return f"{self.name}({', '.join(str(a) for a in self.args)})"

# ============================================================
# FORMULA HIERARCHY
# ============================================================
@dataclass(frozen=True)
class Formula:
    pass

@dataclass(frozen=True)
class Pred(Formula):
    name: str
    args: Tuple[Term, ...]
    def __str__(self) -> str:
        if not self.args:
            return self.name
        return f"{self.name}({', '.join(str(a) for a in self.args)})"

@dataclass(frozen=True)
class Top(Formula):
    def __str__(self) -> str:
        return "T"

@dataclass(frozen=True)
class Bottom(Formula):
    def __str__(self) -> str:
        return "⊥"

@dataclass(frozen=True)
class Not(Formula):
    sub: Formula
    def __str__(self) -> str:
        return f"~{parenthesise_if_needed(self.sub)}"

@dataclass(frozen=True)
class And(Formula):
    left: Formula
    right: Formula
    def __str__(self) -> str:
        return f"{parenthesise_if_needed(self.left)} ∧ {parenthesise_if_needed(self.right)}"

@dataclass(frozen=True)
class Or(Formula):
    left: Formula
    right: Formula
    def __str__(self) -> str:
        return f"{parenthesise_if_needed(self.left)} ∨ {parenthesise_if_needed(self.right)}"

@dataclass(frozen=True)
class Imply(Formula):
    left: Formula
    right: Formula
    def __str__(self) -> str:
        return f"{parenthesise_if_needed(self.left)} -> {parenthesise_if_needed(self.right)}"

@dataclass(frozen=True)
class Forall(Formula):
    var: Var
    body: Formula
    def __str__(self) -> str:
        return f"∀{self.var}. {self.body}"

@dataclass(frozen=True)
class Exists(Formula):
    var: Var
    body: Formula
    def __str__(self) -> str:
        return f"∃{self.var}. {self.body}"

def parenthesise_if_needed(formula: Formula) -> str:
    if isinstance(formula, (Pred, Top, Bottom, Forall, Exists, Not)):
        return str(formula)
    return f"({formula})"

# ============================================================
# SEQUENTS
# ============================================================
@dataclass(frozen=True)
class Sequent:
    left: Tuple[Formula, ...]
    right: Tuple[Formula, ...]
    def __str__(self) -> str:
        left_str = ", ".join(str(f) for f in self.left)
        right_str = ", ".join(str(f) for f in self.right)
        return f"{left_str} ⊢ {right_str}"

# ============================================================
# TOKENIZER
# ============================================================
class Tokenizer:
    def __init__(self, text: str):
        self.text = text
        self.pos = 0

    def tokenize(self) -> List[str]:
        tokens: List[str] = []
        while self.pos < len(self.text):
            ch = self.text[self.pos]
            if ch.isspace():
                self.pos += 1
                continue
            if self.text.startswith("->", self.pos):
                tokens.append("->")
                self.pos += 2
                continue
            if ch in "(),.":
                tokens.append(ch)
                self.pos += 1
                continue
            if ch in "∧∨∀∃⊤⊥":
                tokens.append(ch)
                self.pos += 1
                continue
            if ch == '~':
                tokens.append("~")
                self.pos += 1
                continue
            if ch.isalpha() or ch == "_":
                start = self.pos
                self.pos += 1
                while (self.pos < len(self.text) and
                       (self.text[self.pos].isalnum() or self.text[self.pos] == "_")):
                    self.pos += 1
                tokens.append(self.text[start:self.pos])
                continue
            raise ValueError(f"Unexpected character: '{ch}' at position {self.pos}")
        return tokens

# ============================================================
# PARSER
# ============================================================
# Variable naming convention:
#   - Single lowercase letters (a-z) used as quantifier-bound names become Var
#   - Inside a quantifier scope they are tracked in bound_vars
#   - Everything else is Const at term level, Pred at formula level
class Parser:
    def __init__(self, tokens: List[str]):
        self.tokens = tokens
        self.pos = 0
        # Tracks variable names bound by active quantifiers
        self.bound_vars: set = set()

    def parse(self) -> Formula:
        formula = self.parse_implication()
        if not self.at_end():
            raise ValueError(f"Unexpected tokens at end of input: {self.tokens[self.pos:]}")
        return formula

    def parse_implication(self) -> Formula:
        left = self.parse_disjunction()
        if self.match("->"):
            right = self.parse_implication()
            return Imply(left, right)
        return left

    def parse_disjunction(self) -> Formula:
        left = self.parse_conjunction()
        while self.match("∨"):
            right = self.parse_conjunction()
            left = Or(left, right)
        return left

    def parse_conjunction(self) -> Formula:
        left = self.parse_unary()
        while self.match("∧"):
            right = self.parse_unary()
            left = And(left, right)
        return left

    def parse_unary(self) -> Formula:
        if self.match("~"):
            return Not(self.parse_unary())
        if self.match("∀"):
            var_name = self.consume_identifier()
            self.consume(".")
            old_bound = self.bound_vars.copy()
            self.bound_vars.add(var_name)
            body = self.parse_implication()
            self.bound_vars = old_bound
            return Forall(Var(var_name), body)
        if self.match("∃"):
            var_name = self.consume_identifier()
            self.consume(".")
            old_bound = self.bound_vars.copy()
            self.bound_vars.add(var_name)
            body = self.parse_implication()
            self.bound_vars = old_bound
            return Exists(Var(var_name), body)
        if self.peek() == "⊤":
            self.pos += 1
            return Top()
        if self.peek() == "⊥":
            self.pos += 1
            return Bottom()
        return self.parse_atom()

    def parse_atom(self) -> Formula:
        if self.match("("):
            f = self.parse_implication()
            self.consume(")")
            return f
        return self.parse_predicate()

    def parse_predicate(self) -> Formula:
        name = self.consume_identifier()
        # Treat bare T / F / Bot as logical constants ONLY when not followed by '('
        # T(a) is still a predicate; bare T is Top; bare F or Bot is Bottom.
        if name == "T" and self.peek() != "(":
            return Top()
        if name in ("F", "Bot") and self.peek() != "(":
            return Bottom()
        args = []
        if self.match("("):
            args.append(self.parse_term())
            while self.match(","):
                args.append(self.parse_term())
            self.consume(")")
        return Pred(name, tuple(args))

    def parse_term(self) -> Term:
        name = self.consume_identifier()
        if self.match("("):
            args = [self.parse_term()]
            while self.match(","):
                args.append(self.parse_term())
            self.consume(")")
            return Func(name, tuple(args))
        # A name is a variable if it was bound by an enclosing quantifier
        if name in self.bound_vars:
            return Var(name)
        return Const(name)

    def match(self, token: str) -> bool:
        if self.peek() == token:
            self.pos += 1
            return True
        return False

    def consume(self, token: str):
        if not self.match(token):
            got = self.peek()
            raise ValueError(f"Expected '{token}', got '{got}'")

    def consume_identifier(self) -> str:
        token = self.peek()
        if token is None or not token[0].isalpha():
            raise ValueError(f"Expected identifier, got '{token}'")
        self.pos += 1
        return token

    def peek(self) -> Optional[str]:
        if self.pos >= len(self.tokens):
            return None
        return self.tokens[self.pos]

    def at_end(self) -> bool:
        return self.pos >= len(self.tokens)

# ============================================================
# HELPERS
# ============================================================
def parse_formula(text: str) -> Formula:
    tokens = Tokenizer(text).tokenize()
    return Parser(tokens).parse()

def formula_to_sequent(formula: Formula) -> Sequent:
    return Sequent(left=(), right=(formula,))

# ============================================================
# SUBSTITUTION
# ============================================================
def substitute_in_term(term: Term, var: Var, replacement: Term) -> Term:
    if isinstance(term, Var):
        return replacement if term == var else term
    if isinstance(term, Const):
        return term
    if isinstance(term, Func):
        return Func(term.name,
                    tuple(substitute_in_term(a, var, replacement) for a in term.args))
    return term

def substitute(formula: Formula, var: Var, replacement: Term) -> Formula:
    if isinstance(formula, Pred):
        return Pred(formula.name,
                    tuple(substitute_in_term(a, var, replacement) for a in formula.args))
    if isinstance(formula, Not):
        return Not(substitute(formula.sub, var, replacement))
    if isinstance(formula, And):
        return And(substitute(formula.left, var, replacement),
                   substitute(formula.right, var, replacement))
    if isinstance(formula, Or):
        return Or(substitute(formula.left, var, replacement),
                  substitute(formula.right, var, replacement))
    if isinstance(formula, Imply):
        return Imply(substitute(formula.left, var, replacement),
                     substitute(formula.right, var, replacement))
    if isinstance(formula, Forall):
        if formula.var == var:
            return formula  # bound variable, do not substitute
        return Forall(formula.var, substitute(formula.body, var, replacement))
    if isinstance(formula, Exists):
        if formula.var == var:
            return formula
        return Exists(formula.var, substitute(formula.body, var, replacement))
    return formula

# ============================================================
# FRESH CONSTANT GENERATOR  (FIX: global counter, not depth-based)
# ============================================================
_fresh_counter = 0

def fresh_const() -> Const:
    """Returns a globally unique constant, safe across all branches."""
    global _fresh_counter
    _fresh_counter += 1
    return Const(f"_c{_fresh_counter}")

def reset_fresh_counter():
    global _fresh_counter
    _fresh_counter = 0

# ============================================================
# SEQUENT UTILITIES
# ============================================================
def remove_duplicates(items: Tuple[Formula, ...]) -> Tuple[Formula, ...]:
    result = []
    for item in items:
        if item not in result:
            result.append(item)
    return tuple(result)

def normalise_sequent(sequent: Sequent) -> Sequent:
    return Sequent(remove_duplicates(sequent.left),
                   remove_duplicates(sequent.right))

def terms_in_term(term: Term) -> List[Term]:
    if isinstance(term, (Var, Const)):
        return [term]
    if isinstance(term, Func):
        result = []
        for arg in term.args:
            result.extend(terms_in_term(arg))
        return result
    return []

def terms_in_formula(formula: Formula) -> List[Term]:
    if isinstance(formula, Pred):
        result = []
        for arg in formula.args:
            result.extend(terms_in_term(arg))
        return result
    if isinstance(formula, Not):
        return terms_in_formula(formula.sub)
    if isinstance(formula, (And, Or, Imply)):
        return terms_in_formula(formula.left) + terms_in_formula(formula.right)
    if isinstance(formula, (Forall, Exists)):
        return terms_in_formula(formula.body)
    return []

def constants_in_sequent(sequent: Sequent) -> Tuple[Const, ...]:
    """Collect all constants in the sequent. Always includes c0 as a fallback."""
    seen = []
    for formula in sequent.left + sequent.right:
        for term in terms_in_formula(formula):
            if isinstance(term, Const) and term not in seen:
                seen.append(term)
    if not seen:
        seen.append(Const("c0"))
    return tuple(seen)

# ============================================================
# BASELINE PROVER  (Algorithm 2, faithful implementation)
# ============================================================
def prove(sequent: Sequent, depth: int = 0, stats=None) -> bool:
    """
    Baseline backward proof search (Algorithm 2).
    Applies rules in priority order:
      1. Closing rules: id, TR, FL
      2. Non-branching: ∧L, ∨R, ¬L, ¬R, ∀R, ∃L
      3. Quantifier with single constant c0: ∀L, ∃R
      4. →R (non-branching)
      5. Branching: ∨L, →L, ∧R
    """
    if stats is not None:
        stats["calls"] += 1
    if depth > 50:
        return False

    # ── Closing rules ──
    for f in sequent.left:
        if f in sequent.right:
            return True
    for f in sequent.right:
        if isinstance(f, Top):
            return True
    for f in sequent.left:
        if isinstance(f, Bottom):
            return True

    # ── ∧L ──
    for i, f in enumerate(sequent.left):
        if isinstance(f, And):
            rest = tuple(x for j, x in enumerate(sequent.left) if j != i)
            return prove(Sequent(rest + (f.left, f.right), sequent.right), depth + 1, stats)

    # ── ∨R ──
    for i, f in enumerate(sequent.right):
        if isinstance(f, Or):
            rest = tuple(x for j, x in enumerate(sequent.right) if j != i)
            return prove(Sequent(sequent.left, rest + (f.left, f.right)), depth + 1, stats)

    # ── ¬L ──
    for i, f in enumerate(sequent.left):
        if isinstance(f, Not):
            rest = tuple(x for j, x in enumerate(sequent.left) if j != i)
            return prove(Sequent(rest, sequent.right + (f.sub,)), depth + 1, stats)

    # ── ¬R ──
    for i, f in enumerate(sequent.right):
        if isinstance(f, Not):
            rest = tuple(x for j, x in enumerate(sequent.right) if j != i)
            return prove(Sequent(sequent.left + (f.sub,), rest), depth + 1, stats)

    # ── ∀R ──
    for i, f in enumerate(sequent.right):
        if isinstance(f, Forall):
            c = fresh_const()
            rest = tuple(x for j, x in enumerate(sequent.right) if j != i)
            return prove(Sequent(sequent.left, rest + (substitute(f.body, f.var, c),)),
                         depth + 1, stats)

    # ── ∃L ──
    for i, f in enumerate(sequent.left):
        if isinstance(f, Exists):
            c = fresh_const()
            rest = tuple(x for j, x in enumerate(sequent.left) if j != i)
            return prove(Sequent(rest + (substitute(f.body, f.var, c),), sequent.right),
                         depth + 1, stats)

    # ── ∀L (single constant c0) ──
    for i, f in enumerate(sequent.left):
        if isinstance(f, Forall):
            rest = tuple(x for j, x in enumerate(sequent.left) if j != i)
            new_body = substitute(f.body, f.var, Const("c0"))
            return prove(Sequent(rest + (new_body,), sequent.right), depth + 1, stats)

    # ── ∃R (single constant c0) ──
    for i, f in enumerate(sequent.right):
        if isinstance(f, Exists):
            rest = tuple(x for j, x in enumerate(sequent.right) if j != i)
            new_body = substitute(f.body, f.var, Const("c0"))
            return prove(Sequent(sequent.left, rest + (new_body,)), depth + 1, stats)

    # ── →R ──
    for i, f in enumerate(sequent.right):
        if isinstance(f, Imply):
            rest = tuple(x for j, x in enumerate(sequent.right) if j != i)
            return prove(Sequent(sequent.left + (f.left,), rest + (f.right,)), depth + 1, stats)

    # ── ∨L (branching) ──
    for i, f in enumerate(sequent.left):
        if isinstance(f, Or):
            rest = tuple(x for j, x in enumerate(sequent.left) if j != i)
            return (prove(Sequent(rest + (f.left,), sequent.right), depth + 1, stats) and
                    prove(Sequent(rest + (f.right,), sequent.right), depth + 1, stats))

    # ── →L (branching) ──
    for i, f in enumerate(sequent.left):
        if isinstance(f, Imply):
            rest = tuple(x for j, x in enumerate(sequent.left) if j != i)
            return (prove(Sequent(rest, sequent.right + (f.left,)), depth + 1, stats) and
                    prove(Sequent(rest + (f.right,), sequent.right), depth + 1, stats))

    # ── ∧R (branching) ──  FIX: preserve the rest of Δ
    for i, f in enumerate(sequent.right):
        if isinstance(f, And):
            rest = tuple(x for j, x in enumerate(sequent.right) if j != i)
            return (prove(Sequent(sequent.left, rest + (f.left,)), depth + 1, stats) and
                    prove(Sequent(sequent.left, rest + (f.right,)), depth + 1, stats))

    return False

# ============================================================
# IMPROVED PROVER
# ============================================================
def prove_improved(sequent: Sequent, depth: int = 0,
                   visited=None, stats=None) -> bool:
    """
    Improved backward proof search.

    Improvements over baseline:
      1. Sequent normalisation (deduplication of formulae).
      2. Visited-state memoisation to avoid re-exploring identical sequents.
      3. Structural (non-branching) rules before branching rules.
      4. Branching rules (∨L, →L, ∧R) before quantifier instantiation (∀L, ∃R).
         This splits the context first so each branch picks its own witness,
         fixing failures like (P(a)∨P(b)) -> ∃x.P(x).
      5. Exhaustive constant instantiation for ∀L and ∃R.
      6. ∧R preserves the rest of Δ (soundness fix).
    """
    if visited is None:
        visited = set()
    if depth > 50:
        return False
    if stats is not None:
        stats["calls"] += 1

    # Normalise and canonicalise for the visited check
    sequent = normalise_sequent(sequent)
    canonical = Sequent(
        tuple(sorted(sequent.left, key=str)),
        tuple(sorted(sequent.right, key=str))
    )
    if canonical in visited:
        return False
    visited.add(canonical)

    # ── Closing rules ──
    for f in sequent.left:
        if f in sequent.right:
            return True
    for f in sequent.right:
        if isinstance(f, Top):
            return True
    for f in sequent.left:
        if isinstance(f, Bottom):
            return True

    # ── NON-BRANCHING RULES ──

    # ∧L
    for i, f in enumerate(sequent.left):
        if isinstance(f, And):
            rest = tuple(x for j, x in enumerate(sequent.left) if j != i)
            return prove_improved(Sequent(rest + (f.left, f.right), sequent.right),
                                  depth + 1, visited, stats)

    # ∨R
    for i, f in enumerate(sequent.right):
        if isinstance(f, Or):
            rest = tuple(x for j, x in enumerate(sequent.right) if j != i)
            return prove_improved(Sequent(sequent.left, rest + (f.left, f.right)),
                                  depth + 1, visited, stats)

    # ¬L
    for i, f in enumerate(sequent.left):
        if isinstance(f, Not):
            rest = tuple(x for j, x in enumerate(sequent.left) if j != i)
            return prove_improved(Sequent(rest, sequent.right + (f.sub,)),
                                  depth + 1, visited, stats)

    # ¬R
    for i, f in enumerate(sequent.right):
        if isinstance(f, Not):
            rest = tuple(x for j, x in enumerate(sequent.right) if j != i)
            return prove_improved(Sequent(sequent.left + (f.sub,), rest),
                                  depth + 1, visited, stats)

    # ∀R
    for i, f in enumerate(sequent.right):
        if isinstance(f, Forall):
            c = fresh_const()
            rest = tuple(x for j, x in enumerate(sequent.right) if j != i)
            return prove_improved(Sequent(sequent.left, rest + (substitute(f.body, f.var, c),)),
                                  depth + 1, visited, stats)

    # ∃L
    for i, f in enumerate(sequent.left):
        if isinstance(f, Exists):
            c = fresh_const()
            rest = tuple(x for j, x in enumerate(sequent.left) if j != i)
            return prove_improved(Sequent(rest + (substitute(f.body, f.var, c),), sequent.right),
                                  depth + 1, visited, stats)

    # →R  (non-branching — keep before branching rules)
    for i, f in enumerate(sequent.right):
        if isinstance(f, Imply):
            rest = tuple(x for j, x in enumerate(sequent.right) if j != i)
            return prove_improved(Sequent(sequent.left + (f.left,), rest + (f.right,)),
                                  depth + 1, visited, stats)

    # ── BRANCHING RULES (before ∀L/∃R) ──
    # Split the context first so each branch can pick its own witness.
    # Committing to a witness before splitting causes failures like
    # (P(a)∨P(b)) -> ∃x.P(x) where different branches need different constants.

    # ∨L
    for i, f in enumerate(sequent.left):
        if isinstance(f, Or):
            rest = tuple(x for j, x in enumerate(sequent.left) if j != i)
            return (prove_improved(Sequent(rest + (f.left,), sequent.right),
                                   depth + 1, visited.copy(), stats) and
                    prove_improved(Sequent(rest + (f.right,), sequent.right),
                                   depth + 1, visited.copy(), stats))

    # →L
    for i, f in enumerate(sequent.left):
        if isinstance(f, Imply):
            rest = tuple(x for j, x in enumerate(sequent.left) if j != i)
            return (prove_improved(Sequent(rest, sequent.right + (f.left,)),
                                   depth + 1, visited.copy(), stats) and
                    prove_improved(Sequent(rest + (f.right,), sequent.right),
                                   depth + 1, visited.copy(), stats))

    # ∧R
    for i, f in enumerate(sequent.right):
        if isinstance(f, And):
            rest = tuple(x for j, x in enumerate(sequent.right) if j != i)
            return (prove_improved(Sequent(sequent.left, rest + (f.left,)),
                                   depth + 1, visited.copy(), stats) and
                    prove_improved(Sequent(sequent.left, rest + (f.right,)),
                                   depth + 1, visited.copy(), stats))

    # ── QUANTIFIER INSTANTIATION (last — after context is fully split) ──
    # ∀L — exhaustive: try every constant currently in the sequent

    for i, f in enumerate(sequent.left):
        if isinstance(f, Forall):
            rest = tuple(x for j, x in enumerate(sequent.left) if j != i)
            for t in constants_in_sequent(sequent):
                new_body = substitute(f.body, f.var, t)
                if prove_improved(Sequent(rest + (new_body,), sequent.right),
                                  depth + 1, visited.copy(), stats):
                    return True
            return False

    # ∃R — exhaustive: try every constant currently in the sequent
    for i, f in enumerate(sequent.right):
        if isinstance(f, Exists):
            rest = tuple(x for j, x in enumerate(sequent.right) if j != i)
            for t in constants_in_sequent(sequent):
                new_body = substitute(f.body, f.var, t)
                if prove_improved(Sequent(sequent.left, rest + (new_body,)),
                                  depth + 1, visited.copy(), stats):
                    return True
            return False

    return False

# ============================================================
# FILE PARSER
# ============================================================
def parse_formulas_from_file(filename: str) -> List[Formula]:
    """
    Reads formulas from a text file.
    Each non-empty line is treated as one formula.
    Lines starting with # are ignored as comments.
    """
    formulas = []
    with open(filename, "r", encoding="utf-8") as file:
        for line_number, line in enumerate(file, start=1):
            line = line.strip()
            if not line or line.startswith("#"):
                continue
            try:
                formulas.append(parse_formula(line))
            except ValueError as error:
                raise ValueError(f"Parse error on line {line_number}: {line}\n{error}")
    return formulas

# ============================================================
# BENCHMARKING HARNESS
# ============================================================
if __name__ == "__main__":
    formulas = parse_formulas_from_file("benchmark_formulas.txt")

    difficulty_results = {
        "easy":               {"baseline": 0, "improved": 0, "total": 0, "b_time": 0.0, "i_time": 0.0, "b_calls": 0, "i_calls": 0},
        "medium":             {"baseline": 0, "improved": 0, "total": 0, "b_time": 0.0, "i_time": 0.0, "b_calls": 0, "i_calls": 0},
        "structurally hard":  {"baseline": 0, "improved": 0, "total": 0, "b_time": 0.0, "i_time": 0.0, "b_calls": 0, "i_calls": 0},
        "unprovable/stress":  {"baseline": 0, "improved": 0, "total": 0, "b_time": 0.0, "i_time": 0.0, "b_calls": 0, "i_calls": 0},
    }

    baseline_solved = 0
    improved_solved = 0
    baseline_total_time = 0.0
    improved_total_time = 0.0
    baseline_total_calls = 0
    improved_total_calls = 0

    for index, formula in enumerate(formulas, start=1):
        sequent = formula_to_sequent(formula)

        if index <= 300:
            level = "easy"
        elif index <= 600:
            level = "medium"
        elif index <= 900:
            level = "structurally hard"
        else:
            level = "unprovable/stress"

        difficulty_results[level]["total"] += 1

        baseline_stats = {"calls": 0}
        improved_stats = {"calls": 0}

        reset_fresh_counter()
        start = time.perf_counter()
        baseline_result = prove(sequent, stats=baseline_stats)
        baseline_time = time.perf_counter() - start

        reset_fresh_counter()
        start = time.perf_counter()
        improved_result = prove_improved(sequent, stats=improved_stats)
        improved_time = time.perf_counter() - start

        baseline_solved += int(baseline_result)
        improved_solved += int(improved_result)
        difficulty_results[level]["baseline"] += int(baseline_result)
        difficulty_results[level]["improved"] += int(improved_result)
        baseline_total_time += baseline_time
        improved_total_time += improved_time
        baseline_total_calls += baseline_stats["calls"]
        improved_total_calls += improved_stats["calls"]
        difficulty_results[level]["b_time"] += baseline_time
        difficulty_results[level]["i_time"] += improved_time
        difficulty_results[level]["b_calls"] += baseline_stats["calls"]
        difficulty_results[level]["i_calls"] += improved_stats["calls"]

    print("\n================ RESULTS BY DIFFICULTY ================")
    for level, data in difficulty_results.items():
        print(f"\n{level.upper()}:")
        print(f"  Baseline solved: {data['baseline']}/{data['total']}")
        print(f"  Improved solved: {data['improved']}/{data['total']}")
        print(f"  Baseline time:   {data['b_time']:.6f}s")
        print(f"  Improved time:   {data['i_time']:.6f}s")
        print(f"  Baseline calls:  {data['b_calls']}")
        print(f"  Improved calls:  {data['i_calls']}")

    print("\n================ OVERALL SUMMARY ================\n")
    print(f"Total formulas:        {len(formulas)}")
    print(f"Baseline solved:       {baseline_solved}/{len(formulas)}")
    print(f"Improved solved:       {improved_solved}/{len(formulas)}")
    print(f"Baseline total time:   {baseline_total_time:.6f}s")
    print(f"Improved total time:   {improved_total_time:.6f}s")
    print(f"Baseline total calls:  {baseline_total_calls}")
    print(f"Improved total calls:  {improved_total_calls}")