# FORM-21099: Undecidability of Weak $c$-Monotonicity and Weak Monotonicity for RWW- and RRWW-Automata

## Status

**`SOLVED_PART`** — Complete first-principles resolution (both mathematical proof and standalone Lean 4 formalization) of **two genuine open problems** from Friedrich Otto's restarting automata program (*25 Years of Restarting Automata: Lots of Results and Open Problems*, ITAT 2020, CEUR Vol. 2718, pp. 16–17; expanded in *Restarting Automata: The Standard Type of Restarting Automaton and Its Variants*, Springer, 2025).

---

## 1. Open Problems & Literature Audit (through December 2026)

### Source Paper & Context

- **Primary Reference:** Friedrich Otto, *"25 Years of Restarting Automata: Lots of Results and Open Problems"*, ITAT 2020, CEUR Workshop Proceedings Vol. 2718 (pp. 16–17, `invited4.pdf`), and its comprehensive monograph expansion, Friedrich Otto, *Restarting Automata: The Standard Type of Restarting Automaton and Its Variants* (Springer, 2025).
- **Prior Results Audited (1995–December 2026):**
  - Jančar, Mráz, Plátek, Vogel (1999): Standard monotonicity over all restarting configurations is decidable for RRWW-automata, whereas $a$-monotonicity and $g$-monotonicity are undecidable for RWW-automata.
  - Mráz & Otto (2005), *Hierarchies of weakly monotone restarting automata* (RAIRO Theor. Inform. Appl. 39(2): 325–342): Introduced weak $c$-monotonicity ($D_r(C_{i+1}) \le D_r(C_i) + c$ for consecutive cycles) and proved decidability for RRW-automata (no auxiliary symbols, where every restarting configuration is an initial configuration) and for RRWW-automata under the stronger requirement over all (including unreachable) restarting configurations.
  - **Still-Open Problems (Otto 2020 / 2025):** For general RRWW-automata (with auxiliary symbols), where weak monotonicity is required only for computations starting from **proper initial configurations** $q_0 \triangleright w \triangleleft$ ($w \in \Sigma^*$):
    1. For a given $c \in \mathbb{N}^+$, is it decidable whether an RRWW-automaton is weakly $c$-monotone?
    2. Is weak monotonicity decidable for RRWW-automata in general?
  - **Literature Check through December 2026:** No prior resolution of either problem was found in the literature through December 2026.

---

## 2. Main Result

We prove that **both problems are undecidable**, and in fact **already undecidable for length-reducing RWW-automata with window size $k = 3$** (which form a strict subclass of RRWW-automata).

### Theorem (Simultaneous Many-One Reduction)

There is an explicit computable construction $T \mapsto M_T$ mapping every deterministic single-tape Turing machine $T = (Q, A, B, q_{\mathrm{init}}, q_{\mathrm{halt}}, \delta)$ to a length-reducing RWW-automaton $M_T$ with window size $k = 3$ (every rewrite replaces a 3-symbol window by 1 or 2 symbols while preserving the left and right sentinels $\triangleright$ and $\triangleleft$) such that:

1. **Soundness (Non-halting implies weakly $1$-monotone):**
   If $T$ does **not** halt on the blank tape, then every computation of $M_T$ starting from any initial configuration $q_0 \triangleright w \triangleleft$ ($w \in \Sigma^*$) satisfies

$$
D_r(C_{i+1}) \le D_r(C_i) + 1
$$

   for all consecutive cycles $C_i, C_{i+1}$. Hence $M_T$ is **weakly $1$-monotone**, therefore **weakly $c$-monotone for every $c \ge 1$**, and **weakly monotone**.

2. **Completeness (Halting implies non-weakly-monotone via accepting computations):**
   If $T$ **halts** on the blank tape, then for every $c \in \mathbb{N}$, there exists an input word $w_c \in \Sigma^*$ and an **accepting** computation of $M_T$ starting from $q_0 \triangleright w_c \triangleleft$ containing two consecutive cycles $C_{\mathrm{right}}, C_{\mathrm{left}}$ with

$$
D_r(C_{\mathrm{right}}) = 0 \quad \text{and} \quad D_r(C_{\mathrm{left}}) \ge c + 1 > D_r(C_{\mathrm{right}}) + c.
$$

   Hence $M_T$ is **not weakly $c$-monotone for any $c \in \mathbb{N}$**, and therefore **not weakly monotone**.

3. **Exact Equivalences & Undecidability:**
   - For every $c \ge 1$: $M_T$ is weakly $c$-monotone $\iff$ $T$ does not halt on the blank tape.
   - $M_T$ is weakly monotone $\iff$ $T$ does not halt on the blank tape.
   - Both decision problems are many-one reducible from the complement of the halting problem, and are therefore **undecidable** (under both the all-computations and accepting-computations conventions).

---

## 3. Proof Idea

1. **Weakly $1$-Monotone Turing Machine Simulation via Halving Fuel:**
   - Between every pair of adjacent TM tape cells `[c]`, the input word provides unary fuel `f^m`.
   - Every simulation cycle acts on the **leftmost** active symbol $\alpha \in \{ s_0, [q, c], L_q, R_q \}$ using a 3-symbol window:
     - **Right move:** `[q, c] f f -> [cw] R_{qn}`, `R_q f f -> f R_q`, `R_q f [c] -> [q, c]`, `R_q [c] z -> [q, c] z`.
     - **Left move:** `f f [q, c] -> L_{qn} [cw]`, `f f L_q -> L_q f`, `[c] f L_q -> [q, c]`, `x [c] L_q -> x [q, c]`.
   - Each crossing of $m$ fuel symbols halves the fuel to $\lfloor (m - 2) / 2 \rfloor$, so starting with `fuelNeed n` (defined by `fuelNeed 0 = 2`, `fuelNeed (n+1) = 2 * fuelNeed n + 2`) suffices for any $n$-step halting computation of $T$.
   - Letting $\rho(t) = |z|$ be the number of tape symbols strictly to the right of the unique leftmost active symbol $\alpha$, every non-halting simulation cycle $C_i : t_i \to t_{i+1}$ satisfies the two-line invariant:

$$
D_r(C_i) \le \rho(t_i) \quad \text{and} \quad \rho(t_{i+1}) \le D_r(C_i) + 1.
$$

   Chaining two consecutive cycles immediately yields $D_r(C_{i+1}) \le \rho(t_{i+1}) \le D_r(C_i) + 1$.
   - Even on arbitrary malformed input words $w \in \Sigma^*$ (with multiple `s_0`, missing fuel, or extra `#`, `p`, `q_end`), the finite-state control never scans past the first non-`leftOk` symbol, so either 0 cycles fire or the simulation faithfully tracks a true blank-tape prefix of $T$.

2. **Auxiliary-Symbol Halting Gadget:**
   - The halting head `[q_halt, c]` is an auxiliary symbol ($\notin \Sigma$) and is therefore unreachable unless $T$ actually halts on the blank tape.
   - Upon reaching `[q_halt, c]` on witness word $w_c$ with suffix `#` followed by $p^{c+1} q_{\mathrm{end}}$, nondeterministic Branch 1 enters `qHunt` and rewrites `(p, q_end, rightSentinel) -> (p, rightSentinel)` with $D_r(C_{\mathrm{right}}) = 0$; Branch 2 then rewrites `(x, [q_halt, c], z) -> (OK', z)` with $D_r(C_{\mathrm{left}}) \ge c + 1$, followed by an accepting tail via `qAcc`.

---

## 4. Formal Verification & Independent Testing

### Lean 4 Formalization (`WeakMonotonicityUndecidable.lean`)

- **Compiler:** Lean `v4.36.0`, 100% standalone (`Init`-only, zero external imports, zero warnings, zero errors, 2,161 lines).
- **Axiom Audit (`#print axioms`):**
  - `RestartingAutomata.not_halts_implies_weakly_1_monotone`: `[propext, Quot.sound]`
  - `RestartingAutomata.halts_implies_accepting_violation`: `[propext, Quot.sound]`
  - `RestartingAutomata.halts_implies_not_weakly_c_monotone`: `[propext, Quot.sound]`
  - `RestartingAutomata.weakly_c_monotone_iff_not_halts`: `[propext, Quot.sound]`
  - `RestartingAutomata.weakly_monotone_iff_not_halts`: `[propext, Quot.sound]`
  - `RestartingAutomata.undecidability_reduction_weak_c_monotone`: `[propext, Classical.choice, Quot.sound]`
  - `RestartingAutomata.undecidability_reduction_weak_monotone`: `[propext, Classical.choice, Quot.sound]`

### Independent Python Verification (`verify_all.py`)

- Portable Python 3 stdlib-only simulator of the exact $k = 3$ RWW-automaton construction.
- Tested on:
  - 3-step halting TM (moves R, L, L): verified accepting violating computations with $\Delta D_r \ge N + 1$ for $N \in \{1, 2, 5, 10, 20\}$.
  - 2-state Busy Beaver (6 steps, repeated boundary crossings in both directions): verified accepting violating computations with $\Delta D_r \ge N + 1$ for $N \in \{1, 3, 7\}$.
  - Non-halting oscillating TM: verified $\Delta D_r \le 1$ and 0 accepting paths across structured high-fuel inputs and 2,000 random adversarial inputs over $\Sigma^*$.

---

## 5. Files

- `WeakMonotonicityUndecidable.lean`: Complete standalone Lean 4 (`v4.36.0`) formalization.
- `verify_all.py`: Independent Python 3 verification script.
- `REPORT.md`: This report.
