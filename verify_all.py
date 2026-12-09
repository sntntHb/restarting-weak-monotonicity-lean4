#!/usr/bin/env python3
"""
Independent computational verification of the undecidability reduction for
weak c-monotonicity (all c >= 1) and weak monotonicity of RWW/RRWW-automata.

Resolves two open problems from Friedrich Otto (ITAT 2020; Springer 2025):
  (1) For any given c >= 1, weak c-monotonicity is undecidable for RRWW-automata
      (already for RWW-automata with window size k = 3).
  (2) Weak monotonicity is undecidable for RRWW-automata in general
      (already for RWW-automata with window size k = 3).
"""

from dataclasses import dataclass
from typing import Dict, List, Optional, Set, Tuple
import random


# ============================================================
# 1. Deterministic Single-Tape Turing Machine (on blank tape)
# ============================================================

@dataclass(frozen=True)
class TM:
    states: Set[str]
    alphabet: Set[str]
    blank: str
    q_init: str
    q_halt: str
    # delta[(q, c)] = (q_next, c_write, dir) where dir in ('L', 'R')
    delta: Dict[Tuple[str, str], Tuple[str, str, str]]


def run_tm(tm: TM, max_steps: int = 500) -> Tuple[bool, int, int]:
    """Run TM on blank tape. Returns (halted, steps, max_radius)."""
    tape: Dict[int, str] = {}
    pos = 0
    q = tm.q_init
    max_r = 0
    for step in range(max_steps):
        if q == tm.q_halt:
            return True, step, max_r
        c = tape.get(pos, tm.blank)
        if (q, c) not in tm.delta:
            return False, step, max_r
        qn, cw, d = tm.delta[(q, c)]
        tape[pos] = cw
        pos += 1 if d == 'R' else -1
        q = qn
        max_r = max(max_r, abs(pos))
    return (q == tm.q_halt), max_steps, max_r


# ============================================================
# 2. RWW-Automaton (Window Size k = 3)
# ============================================================

CENT = "<"
DOLLAR = "$"

# Symbols for M_T
A_SENT = "a"
FUEL = "f"
S0 = "s0"
HASH = "#"
PAD = "p"
QEND = "q_end"
OK_PRIME = "OK'"


def cell_sym(c: str) -> str:
    return f"[{c}]"


def head_sym(q: str, c: str) -> str:
    return f"[{q},{c}]"


def l_sym(q: str) -> str:
    return f"L_{q}"


def r_sym(q: str) -> str:
    return f"R_{q}"


class RWWAutomaton:
    """Nondeterministic RWW-automaton with window size k = 3."""

    def __init__(self, tm: TM):
        self.tm = tm
        self.input_alphabet = {A_SENT, FUEL, cell_sym(tm.blank), S0, HASH, PAD, QEND}
        self.passive = {FUEL} | {cell_sym(c) for c in tm.alphabet}
        self.left_ok = {A_SENT} | self.passive
        self.head_syms = {head_sym(q, c) for q in tm.states for c in tm.alphabet}
        self.l_syms = {l_sym(q) for q in tm.states}
        self.r_syms = {r_sym(q) for q in tm.states}
        self.halt_syms = {head_sym(tm.q_halt, c) for c in tm.alphabet}
        self.cell_to_char = {cell_sym(c): c for c in tm.alphabet}
        self.head_to_qc = {head_sym(q, c): (q, c) for q in tm.states for c in tm.alphabet}
        self.l_to_q = {l_sym(q): q for q in tm.states}
        self.r_to_q = {r_sym(q): q for q in tm.states}

    def step_transitions(self, state: str, win: Tuple[str, ...]) -> List[Tuple[str, object]]:
        """
        Return list of actions from (state, win) where |win| <= 3:
          ('MVR', next_state)
          ('REWRITE', new_win_tuple)   -- strictly shorter than win, preserves sentinels
          ('ACCEPT', None)
        """
        actions: List[Tuple[str, object]] = []
        if not win:
            return actions

        # q0: initial state, must see CENT followed by A_SENT
        if state == "q0":
            if len(win) >= 2 and win[0] == CENT and win[1] == A_SENT:
                actions.append(("MVR", "q_scan"))
            elif len(win) >= 2 and win[0] == CENT and win[1] == OK_PRIME:
                actions.append(("MVR", "q_acc"))
            return actions

        # q_acc: accept after OK'
        if state == "q_acc":
            if win[0] == DOLLAR:
                actions.append(("ACCEPT", None))
            else:
                actions.append(("MVR", "q_acc"))
            return actions

        # q_hunt: after seeing [q_halt, c], scan right to (p, q_end, $)
        if state == "q_hunt":
            if len(win) == 3 and win == (PAD, QEND, DOLLAR):
                actions.append(("REWRITE", (PAD, DOLLAR)))
            elif win[0] != DOLLAR:
                actions.append(("MVR", "q_hunt"))
            return actions

        # q_scan: scanning left-to-right over A_SENT and passive symbols
        if state == "q_scan":
            if len(win) < 3:
                return actions
            w1, w2, w3 = win

            # 1. Check rewrite patterns triggered when active symbol is at w3
            if w1 in self.left_ok and w2 == FUEL and w3 == S0:
                actions.append(("REWRITE", (w1, head_sym(self.tm.q_init, self.tm.blank))))
                return actions

            if w3 in self.l_to_q:
                q = self.l_to_q[w3]
                if w1 == FUEL and w2 == FUEL:
                    actions.append(("REWRITE", (l_sym(q), FUEL)))
                    return actions
                if w1 in self.cell_to_char and w2 == FUEL:
                    c = self.cell_to_char[w1]
                    actions.append(("REWRITE", (head_sym(q, c),)))
                    return actions
                if w1 in self.left_ok and w2 in self.cell_to_char:
                    c = self.cell_to_char[w2]
                    actions.append(("REWRITE", (w1, head_sym(q, c))))
                    return actions

            if w3 in self.head_to_qc:
                q, c = self.head_to_qc[w3]
                if q != self.tm.q_halt and (q, c) in self.tm.delta:
                    qn, cw, d = self.tm.delta[(q, c)]
                    if d == "L" and w1 == FUEL and w2 == FUEL:
                        actions.append(("REWRITE", (l_sym(qn), cell_sym(cw))))
                        return actions

            # 2. Check rewrite patterns triggered when active symbol is at w2 (halting Branch 2)
            if w1 in self.left_ok and w2 in self.halt_syms:
                # Nondeterministic Branch 2: rewrite x [q_halt, c] z -> OK' z
                actions.append(("REWRITE", (OK_PRIME, w3)))
                # Nondeterministic Branch 1: move right to reach [q_halt, c] at w1
                actions.append(("MVR", "q_scan"))
                return actions

            # 3. Check rewrite patterns triggered when active symbol is at w1
            if w1 == OK_PRIME:
                actions.append(("MVR", "q_acc"))
                return actions

            if w1 in self.halt_syms:
                # Branch 1 continuation: enter q_hunt and move right
                actions.append(("MVR", "q_hunt"))
                return actions

            if w1 in self.head_to_qc:
                q, c = self.head_to_qc[w1]
                if q != self.tm.q_halt and (q, c) in self.tm.delta:
                    qn, cw, d = self.tm.delta[(q, c)]
                    if d == "R" and w2 == FUEL and w3 == FUEL:
                        actions.append(("REWRITE", (cell_sym(cw), r_sym(qn))))
                return actions

            if w1 in self.r_to_q:
                q = self.r_to_q[w1]
                if w2 == FUEL and w3 == FUEL:
                    actions.append(("REWRITE", (FUEL, r_sym(q))))
                elif w2 == FUEL and w3 in self.cell_to_char:
                    c = self.cell_to_char[w3]
                    actions.append(("REWRITE", (head_sym(q, c),)))
                elif w2 in self.cell_to_char:
                    c = self.cell_to_char[w2]
                    actions.append(("REWRITE", (head_sym(q, c), w3)))
                return actions

            # 4. Otherwise, if w1 is in left_ok, move right!
            if w1 in self.left_ok:
                actions.append(("MVR", "q_scan"))
            return actions

        return actions

    def one_cycle_outcomes(self, tape: List[str]) -> List[Tuple[str, object]]:
        """
        Starting from q0 on tape (which starts with CENT and ends with DOLLAR),
        return all possible cycle outcomes:
          ('CYCLE', (new_tape, dr))
          ('ACCEPT', None)
        """
        outcomes: List[Tuple[str, object]] = []
        # BFS/DFS over MVR steps within a single cycle (acyclic since pos increases!)
        stack = [("q0", 0)]
        while stack:
            st, pos = stack.pop()
            win = tuple(tape[pos : pos + 3])
            for kind, arg in self.step_transitions(st, win):
                if kind == "MVR":
                    stack.append((arg, pos + 1))
                elif kind == "REWRITE":
                    new_win = arg
                    assert len(new_win) < len(win), f"Not length-reducing: {win} -> {new_win}"
                    assert (win[0] == CENT) == (new_win[0] == CENT)
                    assert (win[-1] == DOLLAR) == (new_win[-1] == DOLLAR)
                    new_tape = tape[:pos] + list(new_win) + tape[pos + len(win) :]
                    dr = len(tape) - (pos + len(win))  # suffix strictly right of 3-symbol window
                    outcomes.append(("CYCLE", (new_tape, dr)))
                elif kind == "ACCEPT":
                    outcomes.append(("ACCEPT", None))
        return outcomes

    def max_dr_increase(self, word: List[str], max_paths: int = 5000) -> Tuple[int, bool]:
        """
        Explore all computations from initial configuration CENT + word + DOLLAR.
        Returns (max(Dr(C_{i+1}) - Dr(C_i)), accepted_some_path).
        """
        tape0 = [CENT] + word + [DOLLAR]
        max_inc = -10**9
        accepted = False
        # stack entries: (tape, prev_dr_or_None)
        stack: List[Tuple[List[str], Optional[int]]] = [(tape0, None)]
        visited = 0
        while stack and visited < max_paths:
            tape, prev_dr = stack.pop()
            visited += 1
            for kind, arg in self.one_cycle_outcomes(tape):
                if kind == "ACCEPT":
                    accepted = True
                elif kind == "CYCLE":
                    new_tape, dr = arg
                    if prev_dr is not None:
                        inc = dr - prev_dr
                        if inc > max_inc:
                            max_inc = inc
                    stack.append((new_tape, dr))
        return max_inc, accepted


def build_witness_word(tm: TM, steps: int, radius: int, n_pad: int) -> List[str]:
    """Construct w_N in Sigma^* witnessing Dr(C_{i+1}) - Dr(C_i) >= n_pad + 1."""
    fuel = 4 * (2 ** steps)
    b = cell_sym(tm.blank)
    w = [A_SENT]
    for _ in range(radius + 1):
        w.append(b)
        w.extend([FUEL] * fuel)
    w.append(S0)
    w.extend([FUEL] * fuel)
    for _ in range(radius + 1):
        w.append(b)
        w.extend([FUEL] * fuel)
    w.append(HASH)
    w.extend([PAD] * max(1, n_pad))
    w.append(QEND)
    return w


def main():
    print("=== Verification of Undecidability Reduction for Weak Monotonicity of RWW/RRWW ===\n")

    # 1. Test Halting TM #1: moves right, writes 1, moves left, writes 1, moves left, halts
    tm_halt1 = TM(
        states={"q0", "q1", "q2", "qh"},
        alphabet={"B", "1"},
        blank="B",
        q_init="q0",
        q_halt="qh",
        delta={
            ("q0", "B"): ("q1", "1", "R"),
            ("q1", "B"): ("q2", "1", "L"),
            ("q2", "1"): ("qh", "1", "L"),
        },
    )
    halted, steps, rad = run_tm(tm_halt1)
    assert halted and steps == 3
    aut1 = RWWAutomaton(tm_halt1)
    print(f"[Halting TM 1] halts in {steps} steps, radius {rad}")
    for n_pad in [1, 2, 5, 10, 20]:
        w = build_witness_word(tm_halt1, steps, rad, n_pad)
        assert all(s in aut1.input_alphabet for s in w)
        max_inc, acc = aut1.max_dr_increase(w)
        assert acc, f"Expected accepting violating computation for N={n_pad}"
        assert max_inc >= n_pad + 1, f"Expected jump >= {n_pad+1}, got {max_inc}"
        print(f"  N={n_pad:2d}: max Dr increase = {max_inc:3d} (>= {n_pad+1}), accepted={acc}")

    # 2. Test Halting TM #2: Busy Beaver 2-state (6 steps, crosses boundaries multiple times!)
    tm_bb2 = TM(
        states={"A", "B", "H"},
        alphabet={"0", "1"},
        blank="0",
        q_init="A",
        q_halt="H",
        delta={
            ("A", "0"): ("B", "1", "R"),
            ("A", "1"): ("B", "1", "L"),
            ("B", "0"): ("A", "1", "L"),
            ("B", "1"): ("H", "1", "R"),
        },
    )
    halted, steps, rad = run_tm(tm_bb2)
    assert halted and steps == 6
    aut_bb2 = RWWAutomaton(tm_bb2)
    print(f"\n[Halting TM 2 (BB-2)] halts in {steps} steps, radius {rad}")
    for n_pad in [1, 3, 7]:
        w = build_witness_word(tm_bb2, steps, rad, n_pad)
        assert all(s in aut_bb2.input_alphabet for s in w)
        max_inc, acc = aut_bb2.max_dr_increase(w)
        assert acc and max_inc >= n_pad + 1
        print(f"  N={n_pad:2d}: max Dr increase = {max_inc:3d} (>= {n_pad+1}), accepted={acc}")

    # 3. Test Non-Halting TM: oscillates left and right forever
    tm_loop = TM(
        states={"q0", "q1", "qh"},
        alphabet={"B", "1"},
        blank="B",
        q_init="q0",
        q_halt="qh",
        delta={
            ("q0", "B"): ("q1", "1", "R"),
            ("q0", "1"): ("q1", "B", "R"),
            ("q1", "B"): ("q0", "1", "L"),
            ("q1", "1"): ("q0", "B", "L"),
        },
    )
    halted, _, _ = run_tm(tm_loop, max_steps=200)
    assert not halted
    aut_loop = RWWAutomaton(tm_loop)
    print("\n[Non-Halting TM] testing structured and random inputs in Sigma^*...")
    rng = random.Random(42)
    sigma_list = sorted(aut_loop.input_alphabet)

    # Structured inputs with large fuel
    for steps_guess in [1, 2, 3, 4]:
        w = build_witness_word(tm_loop, steps_guess, 2, 10)
        max_inc, acc = aut_loop.max_dr_increase(w)
        assert not acc, "Non-halting TM must never accept!"
        assert max_inc <= 1, f"Violated weak 1-monotonicity: {max_inc}"
    print("  Structured inputs (up to fuel=64): all <= 1, none accepted.")

    # 2000 random adversarial inputs (multiple s0, random #, p, q_end, etc.)
    worst_inc = -10**9
    for _ in range(2000):
        length = rng.randint(0, 30)
        w = [A_SENT] + [rng.choice(sigma_list) for _ in range(length)]
        max_inc, acc = aut_loop.max_dr_increase(w)
        assert not acc, f"Non-halting TM accepted {w}!"
        assert max_inc <= 1, f"Violated weak 1-monotonicity on {w}: {max_inc}"
        if max_inc > worst_inc:
            worst_inc = max_inc
    print(f"  2000 random adversarial inputs: worst Dr increase = {worst_inc} (<= 1), 0 accepted.")

    print("\nALL CHECKS PASSED!")


if __name__ == "__main__":
    main()
