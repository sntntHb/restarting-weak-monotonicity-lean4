# Undecidability of Weak Monotonicity for RWW- and RRWW-Automata in Lean 4

[![Lean 4](https://img.shields.io/badge/Lean-4.36.0_(Init--only)-blue)](https://lean-lang.org/)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)
[![unsolved-science PR #4810](https://img.shields.io/badge/unsolved--science-PR_%234810-brightgreen)](https://github.com/Okidoki9903/unsolved-science/pull/4810)
[![Verify Lean 4](https://github.com/sntntHb/restarting-weak-monotonicity-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/restarting-weak-monotonicity-lean4/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25076089.svg)](https://doi.org/10.5281/zenodo.25076089)

Standalone pure Lean 4 (`v4.36.0`, `Init`-only, zero external imports, zero custom axioms) first-principles negative resolution of **two open decidability problems** from Friedrich Otto, *25 Years of Restarting Automata: Lots of Results and Open Problems*, ITAT 2020, CEUR Workshop Proceedings Vol. 2718, pp. 16–17 (`FORM-21099`).

## Main Results

For general RRWW-automata (with auxiliary symbols) where weak $c$-monotonicity ($D_r(C_{i+1}) \le D_r(C_i) + c$) is required over computations starting from proper initial configurations over $\Sigma^*$:

1. **Undecidability of Weak $c$-Monotonicity (`weakly_c_monotone_iff_not_halts`, `undecidability_reduction_weak_c_monotone`):** For every $c \ge 1$, deciding whether an RWW-automaton (and hence an RRWW-automaton) is weakly $c$-monotone is **undecidable**, already for window size $k = 3$.
2. **Undecidability of Weak Monotonicity (`weakly_monotone_iff_not_halts`, `undecidability_reduction_weak_monotone`):** Deciding whether an RWW-automaton (and hence an RRWW-automaton) is weakly monotone is **undecidable**, already for window size $k = 3$.
3. **Simultaneous Many-One Reduction (`not_halts_implies_weakly_1_monotone`, `halts_implies_accepting_violation`):** Constructs an explicit computable mapping $T \mapsto \mathrm{buildRWW}(T)$ from deterministic single-tape Turing machines on the blank tape to length-reducing $k = 3$ RWW-automata such that:
   - If $T$ does not halt, $\mathrm{buildRWW}(T)$ is weakly $1$-monotone on all computations from proper initial configurations.
   - If $T$ halts, for every $c \in \mathbb{N}$ there is an accepting computation violating weak $c$-monotonicity ($D_r(C_{\mathrm{right}}) = 0$, $D_r(C_{\mathrm{left}}) \ge c + 1$).

## Files

- [`WeakMonotonicityUndecidable.lean`](WeakMonotonicityUndecidable.lean) — 2,161-line standalone pure Lean 4 (`Init`-only) formalization (core equivalence theorems audited to `[propext, Quot.sound]`, undecidability reductions to `[propext, Classical.choice, Quot.sound]`).
- [`verify_all.py`](verify_all.py) — portable stdlib-only simulator verifying the $k = 3$ RWW construction on halting TMs (including 2-state Busy Beaver) and non-halting TMs (structured inputs + 2,000 random adversarial inputs).
- [`REPORT.md`](REPORT.md) — full literature audit (through Dec 2026), proof overview, and axiom audit.

## Verification

```bash
lean WeakMonotonicityUndecidable.lean
python3 verify_all.py
```
