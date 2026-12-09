/-
  Undecidability of Weak c-Monotonicity (for all c >= 1) and Weak Monotonicity
  for RWW- and RRWW-Automata.

  Resolves two open problems from Friedrich Otto's survey & monograph:
    - "25 Years of Restarting Automata: Lots of Results and Open Problems" (ITAT 2020)
    - "Restarting Automata: The Standard Type of Restarting Automaton and Its Variants" (Springer 2025)

  Main results (100% standalone pure Lean 4, Init-only, zero external imports, complete proofs):
    1. `not_halts_implies_weakly_1_monotone`:
         If a deterministic single-tape Turing machine T does not halt on the blank tape,
         then `buildRWW T` (an RWW-automaton with window size k = 3) is weakly 1-monotone
         (hence weakly c-monotone for all c >= 1, and weakly monotone).
    2. `halts_implies_not_weakly_c_monotone`:
         If T halts on the blank tape, then for every c : Nat, `buildRWW T` is NOT weakly
         c-monotone (witnessed by an accepting computation from an initial configuration
         with Dr(C_{i+1}) > Dr(C_i) + c), hence NOT weakly monotone.
    3. `weakly_c_monotone_iff_not_halts` (for all c >= 1) and `weakly_monotone_iff_not_halts`:
         Exact computable many-one reduction from the complement of the halting problem.
-/

namespace RestartingAutomata

/-! ## Section 1: Deterministic Single-Tape Turing Machines -/

inductive Dir where
  | L
  | R
deriving DecidableEq

structure TM (Q A : Type) where
  blank  : A
  q_init : Q
  q_halt : Q
  delta  : Q → A → Option (Q × A × Dir)

structure TMConfig (Q A : Type) where
  left  : List A   -- reversed: head is cell immediately left of head
  cur   : A        -- symbol under head
  right : List A   -- head is cell immediately right of head
  state : Q

def TMConfig.init {Q A : Type} (T : TM Q A) : TMConfig Q A :=
  { left := [], cur := T.blank, right := [], state := T.q_init }

def TMStep {Q A : Type} (T : TM Q A) (c c' : TMConfig Q A) : Prop :=
  c.state ≠ T.q_halt ∧
  ∃ q' cw d, T.delta c.state c.cur = some (q', cw, d) ∧
    match d with
    | Dir.R =>
        c' = { left := cw :: c.left
               cur := c.right.headD T.blank
               right := c.right.tail
               state := q' }
    | Dir.L =>
        c' = { left := c.left.tail
               cur := c.left.headD T.blank
               right := cw :: c.right
               state := q' }

inductive TMReach {Q A : Type} (T : TM Q A) : TMConfig Q A → TMConfig Q A → Prop where
  | refl (c : TMConfig Q A) : TMReach T c c
  | step {c1 c2 c3 : TMConfig Q A} : TMStep T c1 c2 → TMReach T c2 c3 → TMReach T c1 c3

inductive TMReachN {Q A : Type} (T : TM Q A) : Nat → TMConfig Q A → TMConfig Q A → Prop where
  | zero (c : TMConfig Q A) : TMReachN T 0 c c
  | succ {n : Nat} {c1 c2 c3 : TMConfig Q A} :
      TMStep T c1 c2 → TMReachN T n c2 c3 → TMReachN T (n + 1) c1 c3

theorem TMReach.trans {Q A : Type} {T : TM Q A} {c1 c2 c3 : TMConfig Q A}
    (h1 : TMReach T c1 c2) (h2 : TMReach T c2 c3) : TMReach T c1 c3 := by
  induction h1 with
  | refl => exact h2
  | step hs _ ih => exact TMReach.step hs (ih h2)

theorem TMReach.snoc {Q A : Type} {T : TM Q A} {c1 c2 c3 : TMConfig Q A}
    (h1 : TMReach T c1 c2) (h2 : TMStep T c2 c3) : TMReach T c1 c3 :=
  h1.trans (TMReach.step h2 (TMReach.refl c3))

theorem TMReach.to_reachN {Q A : Type} {T : TM Q A} {c1 c2 : TMConfig Q A}
    (h : TMReach T c1 c2) : ∃ n, TMReachN T n c1 c2 := by
  induction h with
  | refl c => exact ⟨0, TMReachN.zero c⟩
  | step hs _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, TMReachN.succ hs hn⟩

def TMHalts {Q A : Type} (T : TM Q A) : Prop :=
  ∃ cfg, TMReach T (TMConfig.init T) cfg ∧ cfg.state = T.q_halt

/-! ### Tape Equivalence up to Trailing Blanks -/

def SameTape {A : Type} (b : A) (l1 l2 : List A) : Prop :=
  ∀ i : Nat, l1.getD i b = l2.getD i b

theorem SameTape.refl {A : Type} (b : A) (l : List A) : SameTape b l l :=
  fun _ => rfl

theorem SameTape.symm {A : Type} {b : A} {l1 l2 : List A} (h : SameTape b l1 l2) :
    SameTape b l2 l1 :=
  fun i => (h i).symm

theorem SameTape.headD {A : Type} {b : A} {l1 l2 : List A} (h : SameTape b l1 l2) :
    l1.headD b = l2.headD b := by
  have h0 := h 0
  cases l1 <;> cases l2 <;> simp [List.getD, List.headD] at h0 ⊢ <;> exact h0

theorem SameTape.tail {A : Type} {b : A} {l1 l2 : List A} (h : SameTape b l1 l2) :
    SameTape b l1.tail l2.tail := by
  intro i
  have hi := h (i + 1)
  cases l1 <;> cases l2 <;> simp [List.getD] at hi ⊢ <;> exact hi

theorem SameTape.cons {A : Type} {b : A} (x : A) {l1 l2 : List A} (h : SameTape b l1 l2) :
    SameTape b (x :: l1) (x :: l2) := by
  intro i
  cases i with
  | zero => rfl
  | succ j => simpa [List.getD] using h j

theorem SameTape.nil_of_all_blank {A : Type} (b : A) (l : List A)
    (h : ∀ x ∈ l, x = b) : SameTape b [] l := by
  intro i
  induction l generalizing i with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero =>
      have hx : x = b := h x (List.mem_cons_self ..)
      simp [List.getD, hx]
    | succ j =>
      have hxs : ∀ y ∈ xs, y = b := fun y hy => h y (List.mem_cons_of_mem x hy)
      simpa [List.getD] using ih hxs j

def ConfigEquiv {Q A : Type} (T : TM Q A) (c1 c2 : TMConfig Q A) : Prop :=
  c1.state = c2.state ∧ c1.cur = c2.cur ∧
  SameTape T.blank c1.left c2.left ∧ SameTape T.blank c1.right c2.right

theorem ConfigEquiv.symm {Q A : Type} {T : TM Q A} {c1 c2 : TMConfig Q A}
    (h : ConfigEquiv T c1 c2) : ConfigEquiv T c2 c1 :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩

theorem TMStep_respects_equiv {Q A : Type} {T : TM Q A} {c1 c2 c1' : TMConfig Q A}
    (heq : ConfigEquiv T c1 c2) (hstep : TMStep T c1 c1') :
    ∃ c2', TMStep T c2 c2' ∧ ConfigEquiv T c1' c2' := by
  rcases heq with ⟨hst, hcur, hL, hR⟩
  rcases hstep with ⟨hne, q', cw, d, hdel, hcfg⟩
  cases d with
  | R =>
    subst hcfg
    refine ⟨{ left := cw :: c2.left, cur := c2.right.headD T.blank,
              right := c2.right.tail, state := q' }, ?_, ?_⟩
    · exact ⟨hst ▸ hne, q', cw, Dir.R, hst ▸ hcur ▸ hdel, rfl⟩
    · exact ⟨rfl, hR.headD, hL.cons cw, hR.tail⟩
  | L =>
    subst hcfg
    refine ⟨{ left := c2.left.tail, cur := c2.left.headD T.blank,
              right := cw :: c2.right, state := q' }, ?_, ?_⟩
    · exact ⟨hst ▸ hne, q', cw, Dir.L, hst ▸ hcur ▸ hdel, rfl⟩
    · exact ⟨rfl, hL.headD, hL.tail, hR.cons cw⟩

theorem TMReachN_respects_equiv {Q A : Type} {T : TM Q A} {n : Nat} {c1 c2 c1' : TMConfig Q A}
    (heq : ConfigEquiv T c1 c2) (hr : TMReachN T n c1 c1') :
    ∃ c2', TMReachN T n c2 c2' ∧ ConfigEquiv T c1' c2' := by
  induction hr generalizing c2 with
  | zero => exact ⟨c2, TMReachN.zero c2, heq⟩
  | succ hs _ ih =>
    obtain ⟨c2m, hs2, heqm⟩ := TMStep_respects_equiv heq hs
    obtain ⟨c2', hr2, heq'⟩ := ih heqm
    exact ⟨c2', TMReachN.succ hs2 hr2, heq'⟩

/-! ## Section 2: First-Principles RWW-Automata and Weak Monotonicity -/

inductive TapeSym (Γ : Type) where
  | cent
  | sym (x : Γ)
  | dollar
deriving DecidableEq

inductive Action (St Γ : Type) where
  | mvr (next : St)
  | rewrite (rhs : List (TapeSym Γ))
  | accept

/-- A length-reducing RWW-automaton (a strict subclass of RRWW-automata, restarting
    immediately after every rewrite operation). -/
structure RWWAutomaton (St In Wk : Type) where
  embed  : In → Wk
  q0     : St
  k      : Nat
  delta  : St → List (TapeSym Wk) → Action St Wk → Prop
  window_bound : ∀ st win act, delta st win act → win.length ≤ k
  len_reducing : ∀ st win rhs, delta st win (.rewrite rhs) → rhs.length < win.length
  preserve_cent : ∀ st win rhs, delta st win (.rewrite rhs) →
    (win.head? = some .cent ↔ rhs.head? = some .cent)
  preserve_dollar : ∀ st win rhs, delta st win (.rewrite rhs) →
    (win.getLast? = some .dollar ↔ rhs.getLast? = some .dollar)

/-- Initial tape for an input word `w : List In`. -/
def initTape {St In Wk : Type} (M : RWWAutomaton St In Wk) (w : List In) : List (TapeSym Wk) :=
  .cent :: (w.map (fun a => TapeSym.sym (M.embed a))) ++ [.dollar]

/-- Zero or more MVR steps within a single cycle. -/
inductive MVRSteps {St In Wk : Type} (M : RWWAutomaton St In Wk) :
    St → List (TapeSym Wk) → List (TapeSym Wk) →
    St → List (TapeSym Wk) → List (TapeSym Wk) → Prop where
  | refl (st : St) (l r : List (TapeSym Wk)) : MVRSteps M st l r st l r
  | step {st st' st'' : St} {l l'' : List (TapeSym Wk)} {x : TapeSym Wk}
      {r r'' : List (TapeSym Wk)} :
      x ≠ .dollar →
      M.delta st ((x :: r).take M.k) (.mvr st') →
      MVRSteps M st' (l ++ [x]) r st'' l'' r'' →
      MVRSteps M st l (x :: r) st'' l'' r''

theorem MVRSteps.trans {St In Wk : Type} {M : RWWAutomaton St In Wk}
    {st1 st2 st3 : St} {l1 l2 l3 r1 r2 r3 : List (TapeSym Wk)}
    (h1 : MVRSteps M st1 l1 r1 st2 l2 r2) (h2 : MVRSteps M st2 l2 r2 st3 l3 r3) :
    MVRSteps M st1 l1 r1 st3 l3 r3 := by
  induction h1 with
  | refl => exact h2
  | step hne hdel _ ih => exact MVRSteps.step hne hdel (ih h2)

/-- One complete cycle of an RWW-automaton: scan right via MVR, apply a length-reducing
    rewrite on the window `right.take M.k`, and immediately restart.
    The right-distance `dr` is `(right.drop M.k).length` (distance from window to `$`). -/
def Cycle {St In Wk : Type} (M : RWWAutomaton St In Wk)
    (t t' : List (TapeSym Wk)) (dr : Nat) : Prop :=
  ∃ st left right rhs,
    MVRSteps M M.q0 [] t st left right ∧
    M.delta st (right.take M.k) (.rewrite rhs) ∧
    t' = left ++ rhs ++ right.drop M.k ∧
    dr = (right.drop M.k).length

/-- An accepting tail computation (no rewrite, ends in `accept`). -/
def AcceptsTail {St In Wk : Type} (M : RWWAutomaton St In Wk) (t : List (TapeSym Wk)) : Prop :=
  ∃ st left right,
    MVRSteps M M.q0 [] t st left right ∧
    M.delta st (right.take M.k) .accept

/-- Multi-cycle computation starting from a tape `t0`, recording the sequence of right-distances. -/
inductive Cycles {St In Wk : Type} (M : RWWAutomaton St In Wk) :
    List (TapeSym Wk) → List (TapeSym Wk) → List Nat → Prop where
  | nil (t : List (TapeSym Wk)) : Cycles M t t []
  | cons {t0 t1 t2 : List (TapeSym Wk)} {d : Nat} {ds : List Nat} :
      Cycle M t0 t1 d → Cycles M t1 t2 ds → Cycles M t0 t2 (d :: ds)

theorem Cycles.trans {St In Wk : Type} {M : RWWAutomaton St In Wk}
    {t0 t1 t2 : List (TapeSym Wk)} {ds1 ds2 : List Nat}
    (h1 : Cycles M t0 t1 ds1) (h2 : Cycles M t1 t2 ds2) :
    Cycles M t0 t2 (ds1 ++ ds2) := by
  induction h1 with
  | nil => exact h2
  | cons hc _ ih => exact Cycles.cons hc (ih h2)

theorem Cycles.single {St In Wk : Type} {M : RWWAutomaton St In Wk}
    {t0 t1 : List (TapeSym Wk)} {d : Nat} (h : Cycle M t0 t1 d) :
    Cycles M t0 t1 [d] :=
  Cycles.cons h (Cycles.nil t1)

/-- Every consecutive pair `(d1, d2)` in `ds` satisfies `d2 ≤ d1 + c`. -/
def WeaklyCMonotoneSeq (c : Nat) : List Nat → Prop
  | [] => True
  | [_] => True
  | d1 :: d2 :: rest => d2 ≤ d1 + c ∧ WeaklyCMonotoneSeq c (d2 :: rest)

/-- An RWW-automaton is weakly c-monotone (on all computations starting from proper
    initial configurations `q0 ¢ w $`, `w ∈ In*`) iff every cycle sequence from every
    initial tape satisfies `WeaklyCMonotoneSeq c`. -/
def IsWeaklyCMonotone {St In Wk : Type} (M : RWWAutomaton St In Wk) (c : Nat) : Prop :=
  ∀ (w : List In) (t : List (TapeSym Wk)) (drs : List Nat),
    Cycles M (initTape M w) t drs → WeaklyCMonotoneSeq c drs

/-- An RWW-automaton is weakly monotone iff it is weakly c-monotone for some c : Nat. -/
def IsWeaklyMonotone {St In Wk : Type} (M : RWWAutomaton St In Wk) : Prop :=
  ∃ c : Nat, IsWeaklyCMonotone M c

theorem WeaklyCMonotoneSeq.mono {c1 c2 : Nat} (hle : c1 ≤ c2) :
    ∀ {ds : List Nat}, WeaklyCMonotoneSeq c1 ds → WeaklyCMonotoneSeq c2 ds
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: _ :: _, ⟨h1, h2⟩ =>
      ⟨Nat.le_trans h1 (Nat.add_le_add_left hle _), WeaklyCMonotoneSeq.mono hle h2⟩

theorem IsWeaklyCMonotone.mono {St In Wk : Type} {M : RWWAutomaton St In Wk} {c1 c2 : Nat}
    (hle : c1 ≤ c2) (h : IsWeaklyCMonotone M c1) : IsWeaklyCMonotone M c2 :=
  fun w t drs hc => WeaklyCMonotoneSeq.mono hle (h w t drs hc)

theorem WeaklyCMonotoneSeq.not_of_adj {c : Nat} {pre suf : List Nat} {d1 d2 : Nat}
    (hgt : d1 + c < d2) : ¬ WeaklyCMonotoneSeq c (pre ++ d1 :: d2 :: suf) := by
  induction pre with
  | nil =>
    intro h
    exact Nat.not_le_of_gt hgt h.1
  | cons x xs ih =>
    cases xs with
    | nil =>
      intro h
      exact ih h.2
    | cons y ys =>
      intro h
      exact ih h.2

/-! ## Section 3: The Reduction `T ↦ buildRWW T` (Window Size k = 3) -/

inductive InputSym where
  | aSent
  | fuel
  | blankCell
  | s0
  | hash
  | pad
  | qEnd
deriving DecidableEq

inductive WorkSym (Q A : Type) where
  | aSent
  | fuel
  | cell (c : A)
  | s0
  | hash
  | pad
  | qEnd
  | head (q : Q) (c : A)
  | leftM (q : Q)
  | rightM (q : Q)
  | okPrime

inductive AutState where
  | q0
  | qScan
  | qHunt
  | qAcc
deriving DecidableEq

def embedSym {Q A : Type} (T : TM Q A) : InputSym → WorkSym Q A
  | .aSent     => .aSent
  | .fuel      => .fuel
  | .blankCell => .cell T.blank
  | .s0        => .s0
  | .hash      => .hash
  | .pad       => .pad
  | .qEnd      => .qEnd

def isLeftOk {Q A : Type} : WorkSym Q A → Prop
  | .aSent  => True
  | .fuel   => True
  | .cell _ => True
  | _       => False

/-- Inductive transition relation for `buildRWW T` (window size k = 3).
    Every rewrite rule has window length 3 and rhs length 1 or 2, preserving sentinels. -/
inductive BuildDelta {Q A : Type} [DecidableEq Q] (T : TM Q A) :
    AutState → List (TapeSym (WorkSym Q A)) → Action AutState (WorkSym Q A) → Prop where
  | q0_start (w3 : TapeSym (WorkSym Q A)) :
      BuildDelta T .q0 [.cent, .sym .aSent, w3] (.mvr .qScan)
  | qAcc_mvr (x : WorkSym Q A) (rest : List (TapeSym (WorkSym Q A))) :
      rest.length ≤ 2 →
      BuildDelta T .qAcc (.sym x :: rest) (.mvr .qAcc)
  | qAcc_accept :
      BuildDelta T .qAcc [.dollar] .accept
  | qHunt_rewrite :
      BuildDelta T .qHunt [.sym .pad, .sym .qEnd, .dollar] (.rewrite [.sym .pad, .dollar])
  | qHunt_mvr (x : WorkSym Q A) (rest : List (TapeSym (WorkSym Q A))) :
      rest.length ≤ 2 →
      BuildDelta T .qHunt (.sym x :: rest) (.mvr .qHunt)
  | scan_s0 (x : WorkSym Q A) :
      isLeftOk x →
      BuildDelta T .qScan [.sym x, .sym .fuel, .sym .s0]
        (.rewrite [.sym x, .sym (.head T.q_init T.blank)])
  | scan_leftM_fuel (q : Q) :
      BuildDelta T .qScan [.sym .fuel, .sym .fuel, .sym (.leftM q)]
        (.rewrite [.sym (.leftM q), .sym .fuel])
  | scan_leftM_cell_fuel (q : Q) (c : A) :
      BuildDelta T .qScan [.sym (.cell c), .sym .fuel, .sym (.leftM q)]
        (.rewrite [.sym (.head q c)])
  | scan_leftM_cell_adj (x : WorkSym Q A) (q : Q) (c : A) :
      isLeftOk x →
      BuildDelta T .qScan [.sym x, .sym (.cell c), .sym (.leftM q)]
        (.rewrite [.sym x, .sym (.head q c)])
  | scan_head_L (q qn : Q) (c cw : A) :
      q ≠ T.q_halt →
      T.delta q c = some (qn, cw, Dir.L) →
      BuildDelta T .qScan [.sym .fuel, .sym .fuel, .sym (.head q c)]
        (.rewrite [.sym (.leftM qn), .sym (.cell cw)])
  | scan_head_R (q qn : Q) (c cw : A) :
      q ≠ T.q_halt →
      T.delta q c = some (qn, cw, Dir.R) →
      BuildDelta T .qScan [.sym (.head q c), .sym .fuel, .sym .fuel]
        (.rewrite [.sym (.cell cw), .sym (.rightM qn)])
  | scan_rightM_fuel (q : Q) :
      BuildDelta T .qScan [.sym (.rightM q), .sym .fuel, .sym .fuel]
        (.rewrite [.sym .fuel, .sym (.rightM q)])
  | scan_rightM_cell_fuel (q : Q) (c : A) :
      BuildDelta T .qScan [.sym (.rightM q), .sym .fuel, .sym (.cell c)]
        (.rewrite [.sym (.head q c)])
  | scan_rightM_cell_adj (q : Q) (c : A) (z : TapeSym (WorkSym Q A)) :
      z ≠ .cent →
      BuildDelta T .qScan [.sym (.rightM q), .sym (.cell c), z]
        (.rewrite [.sym (.head q c), z])
  | scan_halt_rewrite (x : WorkSym Q A) (c : A) (z : TapeSym (WorkSym Q A)) :
      isLeftOk x →
      z ≠ .cent →
      BuildDelta T .qScan [.sym x, .sym (.head T.q_halt c), z]
        (.rewrite [.sym .okPrime, z])
  | scan_halt_hunt (c : A) (w2 w3 : TapeSym (WorkSym Q A)) :
      BuildDelta T .qScan [.sym (.head T.q_halt c), w2, w3] (.mvr .qHunt)
  | scan_okPrime (w2 w3 : TapeSym (WorkSym Q A)) :
      BuildDelta T .qScan [.sym .okPrime, w2, w3] (.mvr .qAcc)
  | scan_mvr (x : WorkSym Q A) (w2 w3 : TapeSym (WorkSym Q A)) :
      isLeftOk x →
      BuildDelta T .qScan [.sym x, w2, w3] (.mvr .qScan)

def buildRWW {Q A : Type} [DecidableEq Q] (T : TM Q A) :
    RWWAutomaton AutState InputSym (WorkSym Q A) where
  embed := embedSym T
  q0 := .q0
  k := 3
  delta := BuildDelta T
  window_bound := by
    intro st win act h
    cases h <;> simp_all <;> omega
  len_reducing := by
    intro st win rhs h
    cases h <;> simp
  preserve_cent := by
    intro st win rhs h
    cases h <;> simp
  preserve_dollar := by
    intro st win rhs h
    cases h with
    | qHunt_rewrite => simp
    | scan_s0 _ _ => simp
    | scan_leftM_fuel _ => simp
    | scan_leftM_cell_fuel _ _ => simp
    | scan_leftM_cell_adj _ _ _ _ => simp
    | scan_head_L _ _ _ _ _ _ => simp
    | scan_head_R _ _ _ _ _ _ => simp
    | scan_rightM_fuel _ => simp
    | scan_rightM_cell_fuel _ _ => simp
    | scan_rightM_cell_adj _ _ z _ => simp
    | scan_halt_rewrite _ _ z _ _ => simp

/-! ## Section 4: Soundness (¬ TMHalts T → IsWeaklyCMonotone (buildRWW T) 1) -/

def extractCells {Q A : Type} : List (WorkSym Q A) → List A
  | [] => []
  | .cell c :: xs => c :: extractCells xs
  | _ :: xs => extractCells xs

def extractPrefixCells {Q A : Type} : List (TapeSym (WorkSym Q A)) → List A
  | .sym .fuel :: xs => extractPrefixCells xs
  | .sym (.cell c) :: xs => c :: extractPrefixCells xs
  | _ => []

theorem extractCells_append {Q A : Type} (l1 l2 : List (WorkSym Q A)) :
    extractCells (l1 ++ l2) = extractCells l1 ++ extractCells l2 := by
  induction l1 with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [extractCells, ih]

def isSimActive {Q A : Type} (T : TM Q A) : WorkSym Q A → Prop
  | .s0 => True
  | .head q _ => q ≠ T.q_halt
  | .leftM _ => True
  | .rightM _ => True
  | _ => False

def simConfig {Q A : Type} (T : TM Q A) (y : List (WorkSym Q A))
    (α : WorkSym Q A) (z : List (TapeSym (WorkSym Q A))) : TMConfig Q A :=
  match α with
  | .s0 =>
      { left := (extractCells y).reverse
        cur := T.blank
        right := extractPrefixCells z
        state := T.q_init }
  | .head q c =>
      { left := (extractCells y).reverse
        cur := c
        right := extractPrefixCells z
        state := q }
  | .leftM q =>
      let l := (extractCells y).reverse
      { left := l.tail
        cur := l.headD T.blank
        right := extractPrefixCells z
        state := q }
  | .rightM q =>
      let r := extractPrefixCells z
      { left := (extractCells y).reverse
        cur := r.headD T.blank
        right := r.tail
        state := q }
  | _ => TMConfig.init T

def ActiveSimTape {Q A : Type} (T : TM Q A) (t : List (TapeSym (WorkSym Q A)))
    (ρ : Nat) : Prop :=
  ∃ (y : List (WorkSym Q A)) (α : WorkSym Q A) (z : List (TapeSym (WorkSym Q A))),
    t = .cent :: .sym .aSent :: (y.map TapeSym.sym) ++ [.sym α] ++ z ∧
    (∀ x ∈ y, isLeftOk x) ∧
    isSimActive T α ∧
    ρ = z.length ∧
    ∃ cfg, TMReach T (TMConfig.init T) cfg ∧ ConfigEquiv T cfg (simConfig T y α z)

theorem mvr_preserves_append {St In Wk : Type} {M : RWWAutomaton St In Wk}
    {st1 l1 r1 st2 l2 r2} (h : MVRSteps M st1 l1 r1 st2 l2 r2) :
    l1 ++ r1 = l2 ++ r2 := by
  induction h with
  | refl => rfl
  | step _ _ _ ih =>
    simpa [List.append_assoc] using ih

theorem mvr_qScan_invariant {Q A : Type} [DecidableEq Q] (T : TM Q A) :
    ∀ {st1 l1 r1 st2 l2 r2},
      MVRSteps (buildRWW T) st1 l1 r1 st2 l2 r2 →
      st1 = .qScan →
      l1.head? = some .cent →
      (∀ x ∈ l1.tail, ∃ s, x = .sym s ∧ isLeftOk s) →
      (st2 = .qScan ∧ l2.head? = some .cent ∧
        ∀ x ∈ l2.tail, ∃ s, x = .sym s ∧ isLeftOk s) ∨
      (∃ u s v, r1 = u ++ [.sym s] ++ v ∧
        (∀ x ∈ u, ∃ w, x = .sym w ∧ isLeftOk w) ∧
        ((∃ c, s = .head T.q_halt c) ∨ s = .okPrime)) := by
  intro st1 l1 r1 st2 l2 r2 h
  induction h with
  | refl st l r =>
    intro hst hhd hl
    exact Or.inl ⟨hst, hhd, hl⟩
  | @step st st' st'' l l'' x r r'' hne hdel hrest ih =>
    intro hst hhd hl
    subst hst
    generalize hwin : ((x :: r).take (buildRWW T).k) = win at hdel
    cases hdel with
    | scan_mvr x0 w2 w3 hok =>
      have hx_eq : x = TapeSym.sym x0 := by
        simp [buildRWW] at hwin
        exact hwin.1
      subst hx_eq
      have hl' : ∀ y ∈ (l ++ [TapeSym.sym x0]).tail, ∃ s, y = .sym s ∧ isLeftOk s := by
        cases l with
        | nil => simp at hhd
        | cons a as =>
          intro y hy
          simp only [List.cons_append, List.tail_cons, List.mem_append, List.mem_singleton] at hy
          rcases hy with hy | rfl
          · exact hl y hy
          · exact ⟨x0, rfl, hok⟩
      have hhd' : (l ++ [TapeSym.sym x0]).head? = some .cent := by
        cases l with
        | nil => simp at hhd
        | cons a as => simpa using hhd
      rcases ih rfl hhd' hl' with h1 | ⟨u, s, v, hr, hu, hs⟩
      · exact Or.inl h1
      · refine Or.inr ⟨.sym x0 :: u, s, v, ?_, ?_, hs⟩
        · simp [hr]
        · intro y hy
          simp only [List.mem_cons] at hy
          rcases hy with rfl | hy
          · exact ⟨x0, rfl, hok⟩
          · exact hu y hy
    | scan_halt_hunt c w2 w3 =>
      have hx_eq : x = .sym (.head T.q_halt c) := by
        simp [buildRWW] at hwin
        exact hwin.1
      subst hx_eq
      refine Or.inr ⟨[], .head T.q_halt c, r, by simp, by simp, Or.inl ⟨c, rfl⟩⟩
    | scan_okPrime w2 w3 =>
      have hx_eq : x = .sym .okPrime := by
        simp [buildRWW] at hwin
        exact hwin.1
      subst hx_eq
      refine Or.inr ⟨[], .okPrime, r, by simp, by simp, Or.inr rfl⟩

/-- Helper: splitting `ys.map .sym ++ t_tail = u ++ v` when `u` is all `leftOk`
    and `t_tail` does not start with a `leftOk` symbol. -/
theorem split_leftOk_prefix {Q A : Type}
    {ys : List (WorkSym Q A)} {tail u v : List (TapeSym (WorkSym Q A))}
    (htail : ∀ s rest, tail = .sym s :: rest → ¬ isLeftOk s)
    (heq : u ++ v = ys.map TapeSym.sym ++ tail)
    (hu : ∀ x ∈ u, ∃ s, x = .sym s ∧ isLeftOk s) :
    ∃ p s, ys = p ++ s ∧ u = p.map TapeSym.sym ∧ v = s.map TapeSym.sym ++ tail := by
  induction u generalizing ys with
  | nil =>
    exact ⟨[], ys, rfl, rfl, heq⟩
  | cons u0 us ih =>
    obtain ⟨w0, rfl, hw0⟩ := hu u0 (List.mem_cons_self ..)
    cases ys with
    | nil =>
      simp only [List.map_nil, List.nil_append] at heq
      exact False.elim (htail w0 (us ++ v) heq.symm hw0)
    | cons y0 ys' =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq] at heq
      rcases heq with ⟨h1, h2⟩
      cases h1
      have hus : ∀ x ∈ us, ∃ s, x = .sym s ∧ isLeftOk s :=
        fun x hx => hu x (List.mem_cons_of_mem _ hx)
      obtain ⟨p, s, hys', rfl, rfl⟩ := ih h2 hus
      exact ⟨w0 :: p, s, by simp [hys'], rfl, rfl⟩

theorem no_halt_or_ok_before_stop {Q A : Type}
    {ys : List (WorkSym Q A)} {tail u v : List (TapeSym (WorkSym Q A))} {s : WorkSym Q A}
    (hys : ∀ x ∈ ys, isLeftOk x)
    (htail : ∀ w rest, tail = .sym w :: rest → ¬ isLeftOk w ∧ w ≠ s)
    (heq : ys.map TapeSym.sym ++ tail = u ++ [.sym s] ++ v)
    (hu : ∀ x ∈ u, ∃ w, x = .sym w ∧ isLeftOk w)
    (hs_not_ok : ¬ isLeftOk s) : False := by
  have heq' : u ++ (.sym s :: v) = ys.map TapeSym.sym ++ tail := by
    simpa [List.append_assoc] using heq.symm
  obtain ⟨p, q, hys_eq, _, hv⟩ :=
    split_leftOk_prefix (fun w rest h => (htail w rest h).1) heq' hu
  cases q with
  | nil =>
    simp only [List.map_nil, List.nil_append] at hv
    exact (htail s v hv.symm).2 rfl
  | cons q0 qs =>
    simp only [List.map_cons, List.cons_append, List.cons.injEq] at hv
    rcases hv with ⟨h1, _⟩
    cases h1
    have hq0 : isLeftOk s := hys s (by rw [hys_eq]; simp)
    exact hs_not_ok hq0

theorem buildDelta_q0_mvr {Q A : Type} [DecidableEq Q] {T : TM Q A}
    {win : List (TapeSym (WorkSym Q A))} {st' : AutState}
    (h : BuildDelta T .q0 win (.mvr st')) : st' = .qScan := by
  cases h
  rfl

theorem buildDelta_q0_no_rewrite {Q A : Type} [DecidableEq Q] {T : TM Q A}
    {win rhs : List (TapeSym (WorkSym Q A))}
    (h : BuildDelta T .q0 win (.rewrite rhs)) : False := by
  cases h

/-- Key Soundness Lemma: if `¬ TMHalts T` and `ActiveSimTape T t ρ`, then any single cycle
    `Cycle (buildRWW T) t t' dr` satisfies `dr ≤ ρ` and produces `ActiveSimTape T t' ρ'`
    with `ρ' ≤ dr + 1`. -/
theorem cycle_from_activeSimTape {Q A : Type} [DecidableEq Q] (T : TM Q A)
    (hnohalt : ¬ TMHalts T) {t t' : List (TapeSym (WorkSym Q A))} {ρ dr : Nat}
    (hact : ActiveSimTape T t ρ) (hcyc : Cycle (buildRWW T) t t' dr) :
    dr ≤ ρ ∧ ∃ ρ', ActiveSimTape T t' ρ' ∧ ρ' ≤ dr + 1 := by
  rcases hact with ⟨y, α, z, rfl, hy_ok, hα_sim, rfl, cfg, hreach, heq_cfg⟩
  rcases hcyc with ⟨st, left, right, rhs, hmvr, hrew, ht', hdr⟩
  -- Step 1: First MVR step must be q0_start
  cases hmvr with
  | refl =>
    exact False.elim (buildDelta_q0_no_rewrite hrew)
  | @step _ st1 _ _ _ _ _ _ _ hdel0 hmvr1 =>
    have hst1 : st1 = .qScan := buildDelta_q0_mvr hdel0
    subst hst1
    have hα_not_ok : ¬ isLeftOk α := by
      cases α <;> simp [isSimActive, isLeftOk] at hα_sim ⊢
    have hys_ok : ∀ x ∈ (WorkSym.aSent :: y), isLeftOk x := by
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · trivial
      · exact hy_ok x hx
    have hqScan := mvr_qScan_invariant T hmvr1 rfl rfl (by simp)
    cases hqScan with
    | inl hq1 =>
      rcases hq1 with ⟨rfl, hl_hd, hl_tl⟩
      · have happ : left ++ right = .cent :: (.aSent :: y).map TapeSym.sym ++ ([.sym α] ++ z) := by
          have hp := mvr_preserves_append hmvr1
          simpa [List.map_cons, List.cons_append, List.append_assoc] using hp.symm
        cases left with
        | nil => simp at hl_hd
        | cons c0 ls =>
          simp only [List.head?_cons, Option.some.injEq] at hl_hd
          subst hl_hd
          simp only [List.tail_cons] at hl_tl
          simp only [List.cons_append, List.cons.injEq, true_and] at happ
          obtain ⟨p, s, hpy, rfl, hr_eq⟩ := split_leftOk_prefix
            (fun w rest h => by
              simp only [List.nil_append, List.cons.injEq] at h
              rcases h with ⟨h1, _⟩; cases h1; exact hα_not_ok)
            happ hl_tl
          -- Rewrite `right = s.map .sym ++ [.sym α] ++ z`
          -- Every element of p and s is leftOk
          have hp_ok : ∀ x ∈ p, isLeftOk x := fun x hx => hys_ok x (by rw [hpy]; simp [hx])
          have hs_ok : ∀ x ∈ s, isLeftOk x := fun x hx => hys_ok x (by rw [hpy]; simp [hx])
          -- Helper to show head state ≠ T.q_halt whenever we have TMReach to a config with state q
          have not_halt_state : ∀ {q : Q} {cfg' : TMConfig Q A},
              TMReach T (TMConfig.init T) cfg' → cfg'.state = q → q ≠ T.q_halt := by
            intro q cfg' hr hst hq
            exact hnohalt ⟨cfg', hr, hst.trans hq⟩
          -- Helper: p ++ s = .aSent :: y, so if p ≠ [] then p = .aSent :: p', and if s = x :: s' and p = [] then x = .aSent
          -- Now case-split on the rewrite rule `hrew : BuildDelta T .qScan (right.take 3) (.rewrite rhs)`
          rw [hr_eq] at hrew ht' hdr
          simp only [buildRWW] at hrew ht' hdr
          -- Case-split on s (length 0, 1, 2, or ≥ 3)
          cases s with
          | nil =>
            -- s = [], so right = .sym α :: z, p = .aSent :: y
            have hp_eq : p = .aSent :: y := by simpa using hpy.symm
            subst hp_eq
            simp only [List.map_nil, List.nil_append, List.cons_append] at hrew ht' hdr
            -- Since α is NOT leftOk, take 3 starts with .sym α
            cases z with
            | nil =>
              simp at hrew
              cases hrew
            | cons z1 zs1 =>
              cases zs1 with
              | nil =>
                simp at hrew
                cases hrew
              | cons z2 zs2 =>
                simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons,
                  List.drop_zero] at hrew ht' hdr
                cases hrew with
                | scan_s0 _ hok => exact False.elim (hα_not_ok hok)
                | scan_leftM_fuel => exact False.elim (hα_not_ok trivial)
                | scan_leftM_cell_fuel => exact False.elim (hα_not_ok trivial)
                | scan_leftM_cell_adj _ _ _ hok => exact False.elim (hα_not_ok hok)
                | scan_head_L => exact False.elim (hα_not_ok trivial)
                | scan_halt_rewrite _ _ _ hok _ => exact False.elim (hα_not_ok hok)
                | scan_head_R q qn c cw hne hdel =>
                  -- α = .head q c, z1 = .sym .fuel, z2 = .sym .fuel
                  refine ⟨by simp [hdr]; omega, zs2.length, ?_, by simp [hdr]⟩
                  refine ⟨y ++ [.cell cw], .rightM qn, zs2, ?_, ?_, trivial, rfl, ?_⟩
                  · simp [ht', List.map_append, List.append_assoc]
                  · intro x hx
                    simp only [List.mem_append, List.mem_singleton] at hx
                    rcases hx with hx | rfl
                    · exact hy_ok x hx
                    · trivial
                  · have hstep : TMStep T (simConfig T y (.head q c) (.sym .fuel :: .sym .fuel :: zs2))
                        (simConfig T (y ++ [.cell cw]) (.rightM qn) zs2) := by
                      refine ⟨hne, qn, cw, Dir.R, hdel, ?_⟩
                      simp [simConfig, extractCells_append, extractCells, extractPrefixCells]
                    obtain ⟨cfg', hstep_cfg, heq'⟩ := TMStep_respects_equiv heq_cfg.symm hstep
                    exact ⟨cfg', hreach.snoc hstep_cfg, heq'.symm⟩
                | scan_rightM_fuel q =>
                  refine ⟨by simp [hdr]; omega, zs2.length, ?_, by simp [hdr]⟩
                  refine ⟨y ++ [.fuel], .rightM q, zs2, ?_, ?_, trivial, rfl, ?_⟩
                  · simp [ht', List.map_append, List.append_assoc]
                  · intro x hx
                    simp only [List.mem_append, List.mem_singleton] at hx
                    rcases hx with hx | rfl
                    · exact hy_ok x hx
                    · trivial
                  · refine ⟨cfg, hreach, ?_⟩
                    simpa [simConfig, extractCells_append, extractCells, extractPrefixCells] using heq_cfg
                | scan_rightM_cell_fuel q c =>
                  refine ⟨by simp [hdr]; omega, zs2.length, ?_, by simp [hdr]⟩
                  have hne_q : q ≠ T.q_halt := not_halt_state hreach heq_cfg.1
                  refine ⟨y, .head q c, zs2, ?_, hy_ok, hne_q, rfl, ?_⟩
                  · simp [ht', List.append_assoc]
                  · refine ⟨cfg, hreach, ?_⟩
                    simpa [simConfig, extractPrefixCells] using heq_cfg
                | scan_rightM_cell_adj q c z2 _ =>
                  refine ⟨by simp [hdr]; omega, (z2 :: zs2).length, ?_, by simp [hdr]⟩
                  have hne_q : q ≠ T.q_halt := not_halt_state hreach heq_cfg.1
                  refine ⟨y, .head q c, z2 :: zs2, ?_, hy_ok, hne_q, rfl, ?_⟩
                  · simp [ht', List.append_assoc]
                  · refine ⟨cfg, hreach, ?_⟩
                    simpa [simConfig, extractPrefixCells] using heq_cfg
          | cons s1 ss1 =>
            cases ss1 with
            | nil =>
              -- s = [s1], right = .sym s1 :: .sym α :: z
              simp only [List.map_cons, List.map_nil, List.nil_append, List.cons_append] at hrew ht' hdr
              cases z with
              | nil =>
                simp at hrew
                cases hrew
              | cons z1 zs1 =>
                simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons,
                  List.drop_zero] at hrew ht' hdr
                -- Window is [.sym s1, .sym α, z1] where s1 is leftOk and α is NOT leftOk (and α ≠ head q_halt)
                have hs1_ok : isLeftOk s1 := hs_ok s1 (by simp)
                cases hrew with
                | scan_s0 => exact False.elim (hα_not_ok trivial)
                | scan_leftM_fuel => exact False.elim (hα_not_ok trivial)
                | scan_leftM_cell_fuel => exact False.elim (hα_not_ok trivial)
                | scan_leftM_cell_adj => exact False.elim (hα_not_ok trivial)
                | scan_head_L => exact False.elim (hα_not_ok trivial)
                | scan_head_R => exact False.elim hs1_ok
                | scan_rightM_fuel => exact False.elim hs1_ok
                | scan_rightM_cell_fuel => exact False.elim hs1_ok
                | scan_rightM_cell_adj => exact False.elim hs1_ok
                | scan_halt_rewrite _ c _ _ _ =>
                  exact False.elim (hα_sim rfl)
            | cons s2 ss2 =>
              cases ss2 with
              | nil =>
                -- s = [s1, s2], right = .sym s1 :: .sym s2 :: .sym α :: z
                simp only [List.map_cons, List.map_nil, List.nil_append, List.cons_append,
                  List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero] at hrew ht' hdr
                have hs1_ok : isLeftOk s1 := hs_ok s1 (by simp)
                have hs2_ok : isLeftOk s2 := hs_ok s2 (by simp)
                cases hrew with
                | scan_head_R => exact False.elim hs1_ok
                | scan_rightM_fuel => exact False.elim hs1_ok
                | scan_rightM_cell_fuel => exact False.elim hs1_ok
                | scan_rightM_cell_adj => exact False.elim hs1_ok
                | scan_halt_rewrite => exact False.elim hs2_ok
                | scan_s0 _ _ =>
                  -- s1 = s1, s2 = .fuel, α = .s0; rhs = [.sym s1, .sym (.head T.q_init T.blank)]
                  -- p ++ [s1, .fuel] = .aSent :: y
                  have hne_init : T.q_init ≠ T.q_halt := not_halt_state hreach heq_cfg.1
                  cases p with
                  | nil =>
                    -- s1 = .aSent, y = [.fuel]
                    simp only [List.nil_append, List.cons.injEq] at hpy
                    rcases hpy with ⟨rfl, rfl⟩
                    refine ⟨by simp [hdr], z.length, ?_, by simp [hdr]⟩
                    refine ⟨[], .head T.q_init T.blank, z, ?_, by simp, hne_init, rfl, ?_⟩
                    · simp [ht']
                    · refine ⟨cfg, hreach, ?_⟩
                      simpa [simConfig, extractCells] using heq_cfg
                  | cons p0 ps =>
                    simp only [List.cons_append, List.cons.injEq] at hpy
                    rcases hpy with ⟨rfl, hy_eq⟩
                    refine ⟨by simp [hdr], z.length, ?_, by simp [hdr]⟩
                    refine ⟨ps ++ [s1], .head T.q_init T.blank, z, ?_, ?_, hne_init, rfl, ?_⟩
                    · simp [ht', List.map_append, List.append_assoc]
                    · intro x hx
                      simp only [List.mem_append, List.mem_singleton] at hx
                      rcases hx with hx | rfl
                      · exact hp_ok x (List.mem_cons_of_mem _ hx)
                      · exact hs1_ok
                    · refine ⟨cfg, hreach, ?_⟩
                      have hec : extractCells y = extractCells (ps ++ [s1]) := by
                        rw [hy_eq]
                        simp only [extractCells_append]
                        congr 1
                        cases s1 <;> simp [extractCells]
                      simpa [simConfig, hec] using heq_cfg
                | scan_leftM_fuel q =>
                  -- s1 = .fuel, s2 = .fuel, α = .leftM q; rhs = [.sym (.leftM q), .sym .fuel]
                  cases p with
                  | nil => simp at hpy
                  | cons p0 ps =>
                    simp only [List.cons_append, List.cons.injEq] at hpy
                    rcases hpy with ⟨rfl, hy_eq⟩
                    refine ⟨by simp [hdr], (.sym .fuel :: z).length, ?_, by simp [hdr]⟩
                    refine ⟨ps, .leftM q, .sym .fuel :: z, ?_, ?_, trivial, rfl, ?_⟩
                    · simp [ht', List.append_assoc]
                    · intro x hx
                      exact hp_ok x (List.mem_cons_of_mem _ hx)
                    · refine ⟨cfg, hreach, ?_⟩
                      have hec : extractCells y = extractCells ps := by
                        rw [hy_eq]
                        simp [extractCells_append, extractCells]
                      simpa [simConfig, hec, extractPrefixCells] using heq_cfg
                | scan_leftM_cell_fuel q c =>
                  -- s1 = .cell c, s2 = .fuel, α = .leftM q; rhs = [.sym (.head q c)]
                  have hne_q : q ≠ T.q_halt := not_halt_state hreach heq_cfg.1
                  cases p with
                  | nil => simp at hpy
                  | cons p0 ps =>
                    simp only [List.cons_append, List.cons.injEq] at hpy
                    rcases hpy with ⟨rfl, hy_eq⟩
                    refine ⟨by simp [hdr], z.length, ?_, by simp [hdr]⟩
                    refine ⟨ps, .head q c, z, ?_, ?_, hne_q, rfl, ?_⟩
                    · simp [ht', List.append_assoc]
                    · intro x hx
                      exact hp_ok x (List.mem_cons_of_mem _ hx)
                    · refine ⟨cfg, hreach, ?_⟩
                      have hec : (extractCells y).reverse = c :: (extractCells ps).reverse := by
                        rw [hy_eq]
                        simp [extractCells_append, extractCells]
                      simpa [simConfig, hec] using heq_cfg
                | scan_leftM_cell_adj _ q c _ =>
                  -- s1 = s1, s2 = .cell c, α = .leftM q; rhs = [.sym s1, .sym (.head q c)]
                  have hne_q : q ≠ T.q_halt := not_halt_state hreach heq_cfg.1
                  cases p with
                  | nil =>
                    simp only [List.nil_append, List.cons.injEq] at hpy
                    rcases hpy with ⟨rfl, rfl⟩
                    refine ⟨by simp [hdr], z.length, ?_, by simp [hdr]⟩
                    refine ⟨[], .head q c, z, ?_, by simp, hne_q, rfl, ?_⟩
                    · simp [ht']
                    · refine ⟨cfg, hreach, ?_⟩
                      simpa [simConfig, extractCells] using heq_cfg
                  | cons p0 ps =>
                    simp only [List.cons_append, List.cons.injEq] at hpy
                    rcases hpy with ⟨rfl, hy_eq⟩
                    refine ⟨by simp [hdr], z.length, ?_, by simp [hdr]⟩
                    refine ⟨ps ++ [s1], .head q c, z, ?_, ?_, hne_q, rfl, ?_⟩
                    · simp [ht', List.map_append, List.append_assoc]
                    · intro x hx
                      simp only [List.mem_append, List.mem_singleton] at hx
                      rcases hx with hx | rfl
                      · exact hp_ok x (List.mem_cons_of_mem _ hx)
                      · exact hs1_ok
                    · refine ⟨cfg, hreach, ?_⟩
                      have hec : (extractCells y).reverse = c :: (extractCells (ps ++ [s1])).reverse := by
                        rw [hy_eq]
                        have : ps ++ [s1, .cell c] = (ps ++ [s1]) ++ [.cell c] := by simp
                        rw [this, extractCells_append]
                        simp [extractCells]
                      simpa [simConfig, hec] using heq_cfg
                | scan_head_L q qn c cw hne hdel =>
                  -- s1 = .fuel, s2 = .fuel, α = .head q c; rhs = [.sym (.leftM qn), .sym (.cell cw)]
                  cases p with
                  | nil => simp at hpy
                  | cons p0 ps =>
                    simp only [List.cons_append, List.cons.injEq] at hpy
                    rcases hpy with ⟨rfl, hy_eq⟩
                    refine ⟨by simp [hdr], (.sym (.cell cw) :: z).length, ?_, by simp [hdr]⟩
                    refine ⟨ps, .leftM qn, .sym (.cell cw) :: z, ?_, ?_, trivial, rfl, ?_⟩
                    · simp [ht', List.append_assoc]
                    · intro x hx
                      exact hp_ok x (List.mem_cons_of_mem _ hx)
                    · have hec : extractCells y = extractCells ps := by
                        rw [hy_eq]
                        simp [extractCells_append, extractCells]
                      have hstep : TMStep T (simConfig T y (.head q c) z)
                          (simConfig T ps (.leftM qn) (.sym (.cell cw) :: z)) := by
                        refine ⟨hne, qn, cw, Dir.L, hdel, ?_⟩
                        simp [simConfig, hec, extractPrefixCells]
                      obtain ⟨cfg', hstep_cfg, heq'⟩ := TMStep_respects_equiv heq_cfg.symm hstep
                      exact ⟨cfg', hreach.snoc hstep_cfg, heq'.symm⟩
              | cons s3 ss3 =>
                -- s = s1 :: s2 :: s3 :: ss3, all three in window are leftOk!
                -- No rewrite rule in qScan has all 3 symbols leftOk!
                simp only [List.map_cons, List.cons_append, List.take_succ_cons, List.take_zero] at hrew
                have hs1_ok : isLeftOk s1 := hs_ok s1 (by simp)
                have hs2_ok : isLeftOk s2 := hs_ok s2 (by simp)
                have hs3_ok : isLeftOk s3 := hs_ok s3 (by simp)
                cases hrew with
                | scan_s0 => exact False.elim hs3_ok
                | scan_leftM_fuel => exact False.elim hs3_ok
                | scan_leftM_cell_fuel => exact False.elim hs3_ok
                | scan_leftM_cell_adj => exact False.elim hs3_ok
                | scan_head_L => exact False.elim hs3_ok
                | scan_head_R => exact False.elim hs1_ok
                | scan_rightM_fuel => exact False.elim hs1_ok
                | scan_rightM_cell_fuel => exact False.elim hs1_ok
                | scan_rightM_cell_adj => exact False.elim hs1_ok
                | scan_halt_rewrite => exact False.elim hs2_ok
    | inr hq2 =>
      rcases hq2 with ⟨u, s, v, hr1, hu, hs⟩
      · have hsr : (.aSent :: y).map TapeSym.sym ++ ([.sym α] ++ z) = u ++ [.sym s] ++ v := by
          simpa [List.map_cons, List.cons_append, List.append_assoc] using hr1
        have hs_not_ok : ¬ isLeftOk s := by
          rcases hs with ⟨c, rfl⟩ | rfl <;> simp [isLeftOk]
        have hα_ne_s : α ≠ s := by
          intro heq
          subst heq
          rcases hs with ⟨c, rfl⟩ | rfl
          · exact hα_sim rfl
          · exact hα_sim
        exact False.elim (no_halt_or_ok_before_stop hys_ok
          (fun w rest h => by
            simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
            rcases h with ⟨h1, _⟩; cases h1; exact ⟨hα_not_ok, hα_ne_s⟩)
          hsr hu hs_not_ok)

/-- Induction over a sequence of cycles starting from an `ActiveSimTape` proves
    weak 1-monotonicity! -/
theorem cycles_from_activeSimTape_weakly_1 {Q A : Type} [DecidableEq Q] (T : TM Q A)
    (hnohalt : ¬ TMHalts T) :
    ∀ {t t' : List (TapeSym (WorkSym Q A))} {drs : List Nat} {ρ : Nat},
      ActiveSimTape T t ρ →
      Cycles (buildRWW T) t t' drs →
      WeaklyCMonotoneSeq 1 drs ∧ (∀ d, drs.head? = some d → d ≤ ρ) := by
  intro t t' drs
  induction drs generalizing t with
  | nil =>
    intro ρ _ _
    exact ⟨trivial, fun _ h => by simp at h⟩
  | cons d1 ds ih =>
    intro ρ hact hcycs
    cases hcycs with
    | cons hc1 hrest =>
      obtain ⟨hd1_le, ρ', hact', hρ'_le⟩ := cycle_from_activeSimTape T hnohalt hact hc1
      obtain ⟨hmono_rest, hhead_rest⟩ := ih hact' hrest
      refine ⟨?_, fun d hd => by simp at hd; subst hd; exact hd1_le⟩
      cases ds with
      | nil => trivial
      | cons d2 ds' =>
        have hd2_le : d2 ≤ ρ' := hhead_rest d2 rfl
        exact ⟨Nat.le_trans hd2_le hρ'_le, hmono_rest⟩

/-- Split a list of `InputSym` at the first non-leftOk symbol. -/
def isInputLeftOk : InputSym → Bool
  | .aSent     => true
  | .fuel      => true
  | .blankCell => true
  | _          => false

theorem split_input_word (w : List InputSym) :
    (∀ x ∈ w, isInputLeftOk x = true) ∨
    (∃ pre a suf, w = pre ++ a :: suf ∧
      (∀ x ∈ pre, isInputLeftOk x = true) ∧ isInputLeftOk a = false) := by
  induction w with
  | nil => exact Or.inl (by simp)
  | cons x xs ih =>
    cases hx : isInputLeftOk x with
    | false =>
      exact Or.inr ⟨[], x, xs, rfl, by simp, hx⟩
    | true =>
      rcases ih with hall | ⟨pre, a, suf, rfl, hpre, ha⟩
      · refine Or.inl ?_
        intro y hy
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact hx
        · exact hall y hy
      · refine Or.inr ⟨x :: pre, a, suf, rfl, ?_, ha⟩
        intro y hy
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact hx
        · exact hpre y hy

theorem extractCells_embed_blank {Q A : Type} (T : TM Q A) (l : List InputSym) :
    ∀ x ∈ extractCells (l.map (embedSym T)), x = T.blank := by
  induction l with
  | nil => simp [extractCells]
  | cons a as ih =>
    cases a <;> simp only [List.map_cons, embedSym, extractCells]
    · exact ih
    · exact ih
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · rfl
      · exact ih x hx
    · exact ih
    · exact ih
    · exact ih
    · exact ih

theorem extractPrefixCells_embed_blank {Q A : Type} (T : TM Q A) (l : List InputSym) :
    ∀ x ∈ extractPrefixCells (l.map (fun a => TapeSym.sym (embedSym T a)) ++ [.dollar]),
      x = T.blank := by
  induction l with
  | nil => simp [extractPrefixCells]
  | cons a as ih =>
    cases a <;> simp only [List.map_cons, List.cons_append, embedSym, extractPrefixCells]
    · simp
    · exact ih
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · rfl
      · exact ih x hx
    · simp
    · simp
    · simp
    · simp

/-- If a tape starts with `¢ :: aSent :: ys.map .sym ++ tail` where `ys` is all `leftOk`
    and `tail` starts with `.dollar` or `.sym a` where `a ∈ {hash, pad, qEnd}`,
    then NO cycle can fire from this tape! -/
theorem no_cycle_of_dead_tail {Q A : Type} [DecidableEq Q] (T : TM Q A)
    {ys : List (WorkSym Q A)} {tail : List (TapeSym (WorkSym Q A))}
    (hys : ∀ x ∈ ys, isLeftOk x)
    (htail : tail = [.dollar] ∨ ∃ a rest, tail = .sym a :: rest ∧
      (a = .hash ∨ a = .pad ∨ a = .qEnd))
    {t' : List (TapeSym (WorkSym Q A))} {dr : Nat} :
    ¬ Cycle (buildRWW T) (.cent :: .sym .aSent :: ys.map TapeSym.sym ++ tail) t' dr := by
  intro ⟨st, left, right, rhs, hmvr, hrew, _, _⟩
  cases hmvr with
  | refl => exact False.elim (buildDelta_q0_no_rewrite hrew)
  | @step _ st1 _ _ _ _ _ _ _ hdel0 hmvr1 =>
    have hst1 : st1 = .qScan := buildDelta_q0_mvr hdel0
    subst hst1
    have hys_ok : ∀ x ∈ (WorkSym.aSent :: ys), isLeftOk x := by
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · trivial
      · exact hys x hx
    have htail_not_ok : ∀ w rest, tail = .sym w :: rest →
        ¬ isLeftOk w ∧ (∀ c, w ≠ .head T.q_halt c) ∧ w ≠ .okPrime ∧
        w ≠ .s0 ∧ (∀ q, w ≠ .leftM q) ∧ (∀ q, w ≠ .rightM q) ∧
        (∀ q c, w ≠ .head q c) := by
      intro w rest heq
      rcases htail with rfl | ⟨a, rest', heq', ha⟩
      · cases heq
      · rw [heq'] at heq
        cases heq
        rcases ha with rfl | rfl | rfl <;>
          refine ⟨by simp [isLeftOk], by simp, by simp, by simp, by simp, by simp, by simp⟩
    have hqScan := mvr_qScan_invariant T hmvr1 rfl rfl (by simp)
    cases hqScan with
    | inl hq1 =>
      rcases hq1 with ⟨rfl, hl_hd, hl_tl⟩
      · have happ : left ++ right = .cent :: (.aSent :: ys).map TapeSym.sym ++ tail := by
          have hp := mvr_preserves_append hmvr1
          simpa [List.map_cons, List.cons_append, List.append_assoc] using hp.symm
        cases left with
        | nil => simp at hl_hd
        | cons c0 ls =>
          simp only [List.head?_cons, Option.some.injEq] at hl_hd
          subst hl_hd
          simp only [List.tail_cons] at hl_tl
          simp only [List.cons_append, List.cons.injEq, true_and] at happ
          obtain ⟨p, s, hpy, _, hr_eq⟩ := split_leftOk_prefix
            (fun w rest h => (htail_not_ok w rest h).1) happ hl_tl
          have hs_ok : ∀ x ∈ s, isLeftOk x := fun x hx => hys_ok x (by rw [hpy]; simp [hx])
          rw [hr_eq] at hrew
          simp only [buildRWW] at hrew
          cases s with
          | nil =>
            simp only [List.map_nil, List.nil_append] at hrew
            rcases htail with rfl | ⟨a, rest', rfl, ha⟩
            · simp at hrew; cases hrew
            · rcases ha with rfl | rfl | rfl <;>
              (cases rest' with
               | nil => simp at hrew; cases hrew
               | cons z1 zs1 =>
                 cases zs1 with
                 | nil => simp at hrew; cases hrew
                 | cons z2 zs2 =>
                   simp only [List.take_succ_cons, List.take_zero] at hrew
                   cases hrew with
                   | scan_s0 _ hok => exact False.elim hok
                   | scan_leftM_cell_adj _ _ _ hok => exact False.elim hok
                   | scan_halt_rewrite _ _ _ hok _ => exact False.elim hok)
          | cons s1 ss1 =>
            cases ss1 with
            | nil =>
              simp only [List.map_cons, List.map_nil, List.nil_append, List.cons_append] at hrew
              rcases htail with rfl | ⟨a, rest', rfl, ha⟩
              · simp at hrew; cases hrew
              · cases rest' with
                | nil => simp at hrew; cases hrew
                | cons z1 zs1 =>
                  simp only [List.take_succ_cons, List.take_zero] at hrew
                  have hs1_ok : isLeftOk s1 := hs_ok s1 (by simp)
                  rcases ha with rfl | rfl | rfl <;>
                    cases hrew
            | cons s2 ss2 =>
              cases ss2 with
              | nil =>
                simp only [List.map_cons, List.map_nil, List.nil_append, List.cons_append] at hrew
                rcases htail with rfl | ⟨a, rest', rfl, ha⟩
                · simp only [List.take_succ_cons, List.take_zero] at hrew
                  have hs1_ok : isLeftOk s1 := hs_ok s1 (by simp)
                  have hs2_ok : isLeftOk s2 := hs_ok s2 (by simp)
                  cases hrew with
                  | scan_rightM_cell_adj => exact False.elim hs1_ok
                  | scan_halt_rewrite => exact False.elim hs2_ok
                · simp only [List.take_succ_cons, List.take_zero] at hrew
                  have hs1_ok : isLeftOk s1 := hs_ok s1 (by simp)
                  have hs2_ok : isLeftOk s2 := hs_ok s2 (by simp)
                  rcases ha with rfl | rfl | rfl <;>
                    cases hrew with
                    | scan_rightM_cell_adj => exact False.elim hs1_ok
                    | scan_halt_rewrite => exact False.elim hs2_ok
              | cons s3 ss3 =>
                simp only [List.map_cons, List.cons_append, List.take_succ_cons, List.take_zero] at hrew
                have hs1_ok : isLeftOk s1 := hs_ok s1 (by simp)
                have hs2_ok : isLeftOk s2 := hs_ok s2 (by simp)
                have hs3_ok : isLeftOk s3 := hs_ok s3 (by simp)
                cases hrew with
                | scan_s0 => exact False.elim hs3_ok
                | scan_leftM_fuel => exact False.elim hs3_ok
                | scan_leftM_cell_fuel => exact False.elim hs3_ok
                | scan_leftM_cell_adj => exact False.elim hs3_ok
                | scan_head_L => exact False.elim hs3_ok
                | scan_head_R => exact False.elim hs1_ok
                | scan_rightM_fuel => exact False.elim hs1_ok
                | scan_rightM_cell_fuel => exact False.elim hs1_ok
                | scan_rightM_cell_adj => exact False.elim hs1_ok
                | scan_halt_rewrite => exact False.elim hs2_ok
    | inr hq2 =>
      rcases hq2 with ⟨u, s, v, hr1, hu, hs⟩
      · have hsr : (.aSent :: ys).map TapeSym.sym ++ tail = u ++ [.sym s] ++ v := by
          simpa [List.map_cons, List.cons_append, List.append_assoc] using hr1
        have hs_not_ok : ¬ isLeftOk s := by
          rcases hs with ⟨c, rfl⟩ | rfl <;> simp [isLeftOk]
        exact no_halt_or_ok_before_stop hys_ok
          (fun w rest h =>
            ⟨(htail_not_ok w rest h).1, fun hws => by
              subst hws
              rcases hs with ⟨c, rfl⟩ | rfl
              · exact (htail_not_ok _ rest h).2.1 c rfl
              · exact (htail_not_ok _ rest h).2.2.1 rfl⟩)
          hsr hu hs_not_ok

/-- Main Soundness Theorem: if `T` does not halt on the blank tape, then `buildRWW T`
    is weakly 1-monotone (on all computations starting from proper initial configurations). -/
theorem not_halts_implies_weakly_1_monotone {Q A : Type} [DecidableEq Q] (T : TM Q A)
    (hnohalt : ¬ TMHalts T) : IsWeaklyCMonotone (buildRWW T) 1 := by
  intro w t drs hcycs
  cases w with
  | nil =>
    cases hcycs with
    | nil => trivial
    | cons hc _ =>
      rcases hc with ⟨st, left, right, rhs, hmvr, hrew, _, _⟩
      cases hmvr with
      | refl => cases hrew
      | step _ hdel _ => cases hdel
  | cons a0 ws =>
    cases a0 with
    | aSent =>
      rcases split_input_word ws with hall | ⟨pre, a, suf, rfl, hpre, ha⟩
      · -- All symbols in ws are leftOk: dead tail [.dollar]
        cases hcycs with
        | nil => trivial
        | cons hc _ =>
          have hpre_ok : ∀ x ∈ ws.map (embedSym T), isLeftOk x := by
            intro x hx
            rw [List.mem_map] at hx
            rcases hx with ⟨b, hb, rfl⟩
            have hb' := hall b hb
            cases b <;> simp [isInputLeftOk, embedSym, isLeftOk] at hb' ⊢
          have hinit : initTape (buildRWW T) (.aSent :: ws) =
              .cent :: .sym .aSent :: (ws.map (embedSym T)).map TapeSym.sym ++ [.dollar] := by
            simp [initTape, buildRWW, embedSym, List.map_map]
          rw [hinit] at hc
          exact False.elim (no_cycle_of_dead_tail T hpre_ok (Or.inl rfl) hc)
      · have hpre_ok : ∀ x ∈ pre.map (embedSym T), isLeftOk x := by
          intro x hx
          rw [List.mem_map] at hx
          rcases hx with ⟨b, hb, rfl⟩
          have hb' := hpre b hb
          cases b <;> simp [isInputLeftOk, embedSym, isLeftOk] at hb' ⊢
        cases a with
        | aSent => simp [isInputLeftOk] at ha
        | fuel => simp [isInputLeftOk] at ha
        | blankCell => simp [isInputLeftOk] at ha
        | s0 =>
          -- ActiveSimTape!
          let z := suf.map (fun b => TapeSym.sym (embedSym T b)) ++ [.dollar]
          have hact : ActiveSimTape T (initTape (buildRWW T) (.aSent :: (pre ++ .s0 :: suf))) z.length := by
            refine ⟨pre.map (embedSym T), .s0, z, ?_, hpre_ok, trivial, rfl,
              TMConfig.init T, TMReach.refl _, ?_⟩
            · simp [initTape, buildRWW, embedSym, z, List.map_append, List.map_map, List.append_assoc]
            · refine ⟨rfl, rfl, ?_, ?_⟩
              · apply SameTape.nil_of_all_blank
                intro x hx
                simp only [simConfig, List.mem_reverse] at hx
                exact extractCells_embed_blank T pre x hx
              · apply SameTape.nil_of_all_blank
                exact extractPrefixCells_embed_blank T suf
          exact (cycles_from_activeSimTape_weakly_1 T hnohalt hact hcycs).1
        | hash =>
          cases hcycs with
          | nil => trivial
          | cons hc _ =>
            have hinit : initTape (buildRWW T) (.aSent :: (pre ++ .hash :: suf)) =
                .cent :: .sym .aSent :: (pre.map (embedSym T)).map TapeSym.sym ++
                (.sym .hash :: (suf.map (fun b => TapeSym.sym (embedSym T b)) ++ [.dollar])) := by
              simp [initTape, buildRWW, embedSym, List.map_append, List.map_map, List.append_assoc]
            rw [hinit] at hc
            exact False.elim (no_cycle_of_dead_tail T hpre_ok
              (Or.inr ⟨.hash, _, rfl, Or.inl rfl⟩) hc)
        | pad =>
          cases hcycs with
          | nil => trivial
          | cons hc _ =>
            have hinit : initTape (buildRWW T) (.aSent :: (pre ++ .pad :: suf)) =
                .cent :: .sym .aSent :: (pre.map (embedSym T)).map TapeSym.sym ++
                (.sym .pad :: (suf.map (fun b => TapeSym.sym (embedSym T b)) ++ [.dollar])) := by
              simp [initTape, buildRWW, embedSym, List.map_append, List.map_map, List.append_assoc]
            rw [hinit] at hc
            exact False.elim (no_cycle_of_dead_tail T hpre_ok
              (Or.inr ⟨.pad, _, rfl, Or.inr (Or.inl rfl)⟩) hc)
        | qEnd =>
          cases hcycs with
          | nil => trivial
          | cons hc _ =>
            have hinit : initTape (buildRWW T) (.aSent :: (pre ++ .qEnd :: suf)) =
                .cent :: .sym .aSent :: (pre.map (embedSym T)).map TapeSym.sym ++
                (.sym .qEnd :: (suf.map (fun b => TapeSym.sym (embedSym T b)) ++ [.dollar])) := by
              simp [initTape, buildRWW, embedSym, List.map_append, List.map_map, List.append_assoc]
            rw [hinit] at hc
            exact False.elim (no_cycle_of_dead_tail T hpre_ok
              (Or.inr ⟨.qEnd, _, rfl, Or.inr (Or.inr rfl)⟩) hc)
    | fuel =>
      cases hcycs with | nil => trivial | cons hc _ =>
        rcases hc with ⟨_, _, _, _, hmvr, hrew, _, _⟩
        cases hmvr with | refl => cases hrew | step _ hdel _ => cases hdel
    | blankCell =>
      cases hcycs with | nil => trivial | cons hc _ =>
        rcases hc with ⟨_, _, _, _, hmvr, hrew, _, _⟩
        cases hmvr with | refl => cases hrew | step _ hdel _ => cases hdel
    | s0 =>
      cases hcycs with | nil => trivial | cons hc _ =>
        rcases hc with ⟨_, _, _, _, hmvr, hrew, _, _⟩
        cases hmvr with | refl => cases hrew | step _ hdel _ => cases hdel
    | hash =>
      cases hcycs with | nil => trivial | cons hc _ =>
        rcases hc with ⟨_, _, _, _, hmvr, hrew, _, _⟩
        cases hmvr with | refl => cases hrew | step _ hdel _ => cases hdel
    | pad =>
      cases hcycs with | nil => trivial | cons hc _ =>
        rcases hc with ⟨_, _, _, _, hmvr, hrew, _, _⟩
        cases hmvr with | refl => cases hrew | step _ hdel _ => cases hdel
    | qEnd =>
      cases hcycs with | nil => trivial | cons hc _ =>
        rcases hc with ⟨_, _, _, _, hmvr, hrew, _, _⟩
        cases hmvr with | refl => cases hrew | step _ hdel _ => cases hdel

/-! ## Section 5: Completeness (TMHalts T → ∀ c, ¬ IsWeaklyCMonotone (buildRWW T) c) -/

theorem replicate_add_eq {α : Type} (m n : Nat) (x : α) :
    List.replicate (m + n) x = List.replicate m x ++ List.replicate n x := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_add, List.replicate_succ, ih, List.replicate_succ, List.cons_append]

theorem exists_snoc_of_ne_nil {α : Type} {l : List α} (h : l ≠ []) :
    ∃ pre x, l = pre ++ [x] := by
  induction l with
  | nil => exact False.elim (h rfl)
  | cons a as ih =>
    cases as with
    | nil => exact ⟨[], a, rfl⟩
    | cons b bs =>
      obtain ⟨pre, x, heq⟩ := ih (by simp)
      exact ⟨a :: pre, x, by simp [heq]⟩

/-- Helper: MVR in `qScan` across any `leftOk` prefix `p` when `r` has length ≥ 2. -/
theorem mvr_scan_leftOk {Q A : Type} [DecidableEq Q] (T : TM Q A)
    (l : List (TapeSym (WorkSym Q A))) (p : List (WorkSym Q A))
    (r : List (TapeSym (WorkSym Q A)))
    (hp : ∀ x ∈ p, isLeftOk x) (hr : 2 ≤ r.length) :
    MVRSteps (buildRWW T) .qScan l (p.map TapeSym.sym ++ r)
      .qScan (l ++ p.map TapeSym.sym) r := by
  induction p generalizing l with
  | nil =>
    simpa using MVRSteps.refl (M := buildRWW T) AutState.qScan l r
  | cons x xs ih =>
    have hx : isLeftOk x := hp x (List.mem_cons_self ..)
    have hxs : ∀ y ∈ xs, isLeftOk y := fun y hy => hp y (List.mem_cons_of_mem _ hy)
    have hlen : 2 ≤ (xs.map TapeSym.sym ++ r).length := by
      simp only [List.length_append, List.length_map]
      omega
    cases hxsr : xs.map TapeSym.sym ++ r with
    | nil => simp [hxsr] at hlen
    | cons w2 rest2 =>
      cases rest2 with
      | nil => simp [hxsr] at hlen
      | cons w3 rest3 =>
        have hstep : MVRSteps (buildRWW T) .qScan l (.sym x :: w2 :: w3 :: rest3)
            .qScan (l ++ [.sym x]) (w2 :: w3 :: rest3) :=
          MVRSteps.step (by intro h; cases h) (BuildDelta.scan_mvr x w2 w3 hx)
            (MVRSteps.refl _ _ _)
        have hrec := ih (l ++ [.sym x]) hxs
        rw [hxsr] at hrec
        have hcomb := hstep.trans hrec
        simpa [List.map_cons, List.cons_append, List.append_assoc, hxsr] using hcomb

/-- Helper: complete `MVRSteps` from `q0` to `qScan` at position after `¢ :: p`. -/
theorem mvr_from_q0_scan {Q A : Type} [DecidableEq Q] (T : TM Q A)
    (p : List (WorkSym Q A)) (r : List (TapeSym (WorkSym Q A)))
    (hp : ∀ x ∈ p, isLeftOk x) (hr : 2 ≤ r.length) :
    MVRSteps (buildRWW T) .q0 [] (.cent :: .sym .aSent :: p.map TapeSym.sym ++ r)
      .qScan (.cent :: .sym .aSent :: p.map TapeSym.sym) r := by
  have hlen : 1 ≤ (p.map TapeSym.sym ++ r).length := by
    simp only [List.length_append, List.length_map]
    omega
  cases hpr : p.map TapeSym.sym ++ r with
  | nil => simp [hpr] at hlen
  | cons w3 rest3 =>
    have h0 : MVRSteps (buildRWW T) .q0 [] (.cent :: .sym .aSent :: w3 :: rest3)
        .qScan [.cent] (.sym .aSent :: w3 :: rest3) :=
      MVRSteps.step (by intro h; cases h) (BuildDelta.q0_start w3) (MVRSteps.refl _ _ _)
    have h1 := mvr_scan_leftOk T [.cent] (.aSent :: p) r
      (fun x hx => by
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · trivial
        · exact hp x hx)
      hr
    rw [List.map_cons, List.cons_append, hpr] at h1
    simpa [List.map_cons, List.cons_append, hpr] using h0.trans h1

/-- Helper: MVR in `qHunt` across any list of `.sym` elements ending with `r`. -/
theorem mvr_hunt_syms {Q A : Type} [DecidableEq Q] (T : TM Q A)
    (l : List (TapeSym (WorkSym Q A))) (u : List (WorkSym Q A))
    (r : List (TapeSym (WorkSym Q A))) :
    MVRSteps (buildRWW T) .qHunt l (u.map TapeSym.sym ++ r)
      .qHunt (l ++ u.map TapeSym.sym) r := by
  induction u generalizing l with
  | nil => simpa using MVRSteps.refl (M := buildRWW T) AutState.qHunt l r
  | cons x xs ih =>
    have hstep : MVRSteps (buildRWW T) .qHunt l (.sym x :: (xs.map TapeSym.sym ++ r))
        .qHunt (l ++ [.sym x]) (xs.map TapeSym.sym ++ r) :=
      MVRSteps.step (by intro h; cases h)
        (by
          show BuildDelta T .qHunt ((.sym x :: (xs.map TapeSym.sym ++ r)).take 3) (.mvr .qHunt)
          exact BuildDelta.qHunt_mvr x _ (List.length_take_le 2 _))
        (MVRSteps.refl _ _ _)
    have hrec := hstep.trans (ih (l ++ [.sym x]))
    simpa [List.map_cons, List.cons_append, List.append_assoc] using hrec

/-- Helper: MVR in `qAcc` across any list of `.sym` elements to `[.dollar]`. -/
theorem mvr_acc_syms {Q A : Type} [DecidableEq Q] (T : TM Q A)
    (l : List (TapeSym (WorkSym Q A))) (u : List (WorkSym Q A)) :
    MVRSteps (buildRWW T) .qAcc l (u.map TapeSym.sym ++ [.dollar])
      .qAcc (l ++ u.map TapeSym.sym) [.dollar] := by
  induction u generalizing l with
  | nil => simpa using MVRSteps.refl (M := buildRWW T) AutState.qAcc l [TapeSym.dollar]
  | cons x xs ih =>
    have hstep : MVRSteps (buildRWW T) .qAcc l (.sym x :: (xs.map TapeSym.sym ++ [.dollar]))
        .qAcc (l ++ [.sym x]) (xs.map TapeSym.sym ++ [.dollar]) :=
      MVRSteps.step (by intro h; cases h)
        (by
          show BuildDelta T .qAcc ((.sym x :: (xs.map TapeSym.sym ++ [.dollar])).take 3) (.mvr .qAcc)
          exact BuildDelta.qAcc_mvr x _ (List.length_take_le 2 _))
        (MVRSteps.refl _ _ _)
    have hrec := hstep.trans (ih (l ++ [.sym x]))
    simpa [List.map_cons, List.cons_append, List.append_assoc] using hrec

/-- One rewrite cycle at the exact boundary after `¢ :: aSent :: p` (all `leftOk`). -/
theorem cycle_at_scan {Q A : Type} [DecidableEq Q] (T : TM Q A)
    (p : List (WorkSym Q A)) (w1 w2 w3 : TapeSym (WorkSym Q A))
    (suf rhs : List (TapeSym (WorkSym Q A)))
    (hp : ∀ x ∈ p, isLeftOk x)
    (hrew : BuildDelta T .qScan [w1, w2, w3] (.rewrite rhs)) :
    Cycle (buildRWW T)
      (.cent :: .sym .aSent :: p.map TapeSym.sym ++ (w1 :: w2 :: w3 :: suf))
      (.cent :: .sym .aSent :: p.map TapeSym.sym ++ rhs ++ suf)
      suf.length := by
  refine ⟨.qScan, .cent :: .sym .aSent :: p.map TapeSym.sym, w1 :: w2 :: w3 :: suf, rhs, ?_, ?_, ?_, ?_⟩
  · exact mvr_from_q0_scan T p (w1 :: w2 :: w3 :: suf) hp (by simp)
  · simpa [buildRWW] using hrew
  · simp [buildRWW, List.append_assoc]
  · simp [buildRWW]

/-- Fuel-crossing lemma for `rightM q`: moves `rightM q` across `m` fuels, leaving
    `m / 2` fuels behind on the left and `m % 2` fuels ahead on the right. -/
theorem rightM_cross_fuel {Q A : Type} [DecidableEq Q] (T : TM Q A)
    (q : Q) (m : Nat) :
    ∀ (p : List (WorkSym Q A)) (z : List (TapeSym (WorkSym Q A))),
      (∀ x ∈ p, isLeftOk x) →
      ∃ drs, Cycles (buildRWW T)
        (.cent :: .sym .aSent :: p.map TapeSym.sym ++
          (.sym (.rightM q) :: (List.replicate m (TapeSym.sym WorkSym.fuel) ++ z)))
        (.cent :: .sym .aSent :: (p ++ List.replicate (m / 2) WorkSym.fuel).map TapeSym.sym ++
          (.sym (.rightM q) :: (List.replicate (m % 2) (TapeSym.sym WorkSym.fuel) ++ z)))
        drs := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro p z hp
    cases m with
    | zero =>
      exact ⟨[], by simpa using Cycles.nil _⟩
    | succ m1 =>
      cases m1 with
      | zero =>
        exact ⟨[], by simpa using Cycles.nil _⟩
      | succ m2 =>
        have hc : Cycle (buildRWW T)
            (.cent :: .sym .aSent :: p.map TapeSym.sym ++
              (.sym (.rightM q) :: .sym .fuel :: .sym .fuel :: (List.replicate m2 (TapeSym.sym WorkSym.fuel) ++ z)))
            (.cent :: .sym .aSent :: (p ++ [WorkSym.fuel]).map TapeSym.sym ++
              (.sym (.rightM q) :: (List.replicate m2 (TapeSym.sym WorkSym.fuel) ++ z)))
            (List.replicate m2 (TapeSym.sym WorkSym.fuel) ++ z).length := by
          have h := cycle_at_scan T p (.sym (.rightM q)) (.sym .fuel) (.sym .fuel)
            (List.replicate m2 (TapeSym.sym WorkSym.fuel) ++ z) [.sym .fuel, .sym (.rightM q)] hp
            (BuildDelta.scan_rightM_fuel q)
          simpa [List.map_append, List.append_assoc] using h
        have hp' : ∀ x ∈ p ++ [WorkSym.fuel], isLeftOk x := by
          intro x hx
          simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact hp x hx
          · trivial
        obtain ⟨drs, hrec⟩ := ih m2 (by omega) (p ++ [WorkSym.fuel]) z hp'
        refine ⟨(List.replicate m2 (TapeSym.sym WorkSym.fuel) ++ z).length :: drs, ?_⟩
        have hdiv : (m2 + 2) / 2 = m2 / 2 + 1 := by omega
        have hmod : (m2 + 2) % 2 = m2 % 2 := by omega
        rw [hdiv, hmod]
        have hrep : p ++ List.replicate (m2 / 2 + 1) WorkSym.fuel =
            (p ++ [WorkSym.fuel]) ++ List.replicate (m2 / 2) WorkSym.fuel := by
          simp [List.replicate_succ, List.append_assoc]
        rw [hrep]
        have hrep2 : List.replicate (m2 + 2) (TapeSym.sym (WorkSym.fuel : WorkSym Q A)) =
            .sym .fuel :: .sym .fuel :: List.replicate m2 (TapeSym.sym WorkSym.fuel) := by
          simp [List.replicate_succ]
        rw [hrep2]
        exact Cycles.cons hc hrec

/-- Fuel-crossing lemma for `leftM q`: moves `leftM q` left across `m` fuels, leaving
    `m / 2` fuels behind on the right and `m % 2` fuels ahead on the left. -/
theorem leftM_cross_fuel {Q A : Type} [DecidableEq Q] (T : TM Q A)
    (q : Q) (m : Nat) :
    ∀ (p : List (WorkSym Q A)) (z : List (TapeSym (WorkSym Q A))),
      (∀ x ∈ p, isLeftOk x) →
      ∃ drs, Cycles (buildRWW T)
        (.cent :: .sym .aSent :: (p ++ List.replicate m WorkSym.fuel).map TapeSym.sym ++
          (.sym (.leftM q) :: z))
        (.cent :: .sym .aSent :: (p ++ List.replicate (m % 2) WorkSym.fuel).map TapeSym.sym ++
          (.sym (.leftM q) :: (List.replicate (m / 2) (TapeSym.sym WorkSym.fuel) ++ z)))
        drs := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro p z hp
    cases m with
    | zero =>
      exact ⟨[], by simpa using Cycles.nil _⟩
    | succ m1 =>
      cases m1 with
      | zero =>
        exact ⟨[], by simpa using Cycles.nil _⟩
      | succ m2 =>
        have hrep_m : p ++ List.replicate (m2 + 2) (WorkSym.fuel : WorkSym Q A) =
            (p ++ List.replicate m2 WorkSym.fuel) ++ [WorkSym.fuel, WorkSym.fuel] := by
          rw [replicate_add_eq m2 2 WorkSym.fuel, List.append_assoc]
          rfl
        have hp' : ∀ x ∈ p ++ List.replicate m2 WorkSym.fuel, isLeftOk x := by
          intro x hx
          simp only [List.mem_append, List.mem_replicate] at hx
          rcases hx with hx | ⟨_, rfl⟩
          · exact hp x hx
          · trivial
        have hc : Cycle (buildRWW T)
            (.cent :: .sym .aSent :: (p ++ List.replicate (m2 + 2) WorkSym.fuel).map TapeSym.sym ++
              (.sym (.leftM q) :: z))
            (.cent :: .sym .aSent :: (p ++ List.replicate m2 WorkSym.fuel).map TapeSym.sym ++
              (.sym (.leftM q) :: .sym .fuel :: z))
            z.length := by
          rw [hrep_m]
          have h := cycle_at_scan T (p ++ List.replicate m2 WorkSym.fuel)
            (.sym .fuel) (.sym .fuel) (.sym (.leftM q)) z
            [.sym (.leftM q), .sym .fuel] hp' (BuildDelta.scan_leftM_fuel q)
          simpa [List.map_append, List.append_assoc] using h
        obtain ⟨drs, hrec⟩ := ih m2 (by omega) p (.sym .fuel :: z) hp
        refine ⟨z.length :: drs, ?_⟩
        have hdiv : (m2 + 2) / 2 = m2 / 2 + 1 := by omega
        have hmod : (m2 + 2) % 2 = m2 % 2 := by omega
        rw [hdiv, hmod]
        have hrep_r : List.replicate (m2 / 2 + 1) (TapeSym.sym (WorkSym.fuel : WorkSym Q A)) ++ z =
            List.replicate (m2 / 2) (TapeSym.sym WorkSym.fuel) ++ (.sym .fuel :: z) := by
          rw [replicate_add_eq (m2 / 2) 1 (TapeSym.sym WorkSym.fuel)]
          simp [List.append_assoc]
        rw [hrep_r]
        exact Cycles.cons hc hrec

/-- Gap-encoded tape representation for the completeness proof. -/
def renderLeft {Q A : Type} : List (A × Nat) → List (WorkSym Q A)
  | [] => []
  | (c, m) :: rest => renderLeft rest ++ [.cell c] ++ List.replicate m .fuel

def renderRight {Q A : Type} : List (A × Nat) → List (WorkSym Q A)
  | [] => []
  | (c, m) :: rest => List.replicate m .fuel ++ [.cell c] ++ renderRight rest

theorem renderLeft_leftOk {Q A : Type} (l : List (A × Nat)) :
    ∀ x ∈ renderLeft (Q := Q) l, isLeftOk x := by
  induction l with
  | nil => simp [renderLeft]
  | cons cm rest ih =>
    rcases cm with ⟨c, m⟩
    intro x hx
    simp only [renderLeft, List.mem_append, List.mem_singleton, List.mem_replicate] at hx
    rcases hx with (hx | rfl) | ⟨_, rfl⟩
    · exact ih x hx
    · trivial
    · trivial

theorem renderRight_leftOk {Q A : Type} (r : List (A × Nat)) :
    ∀ x ∈ renderRight (Q := Q) r, isLeftOk x := by
  induction r with
  | nil => simp [renderRight]
  | cons cm rest ih =>
    rcases cm with ⟨c, m⟩
    intro x hx
    simp only [renderRight, List.mem_append, List.mem_singleton, List.mem_replicate] at hx
    rcases hx with (⟨_, rfl⟩ | rfl) | hx
    · trivial
    · trivial
    · exact ih x hx

def fuelNeed : Nat → Nat
  | 0 => 2
  | n + 1 => 2 * fuelNeed n + 2

theorem fuelNeed_ge_two (n : Nat) : 2 ≤ fuelNeed n := by
  induction n with
  | zero => exact Nat.le_refl 2
  | succ k _ => simp [fuelNeed]

def AllFuelGe {A : Type} (F : Nat) (l : List (A × Nat)) : Prop :=
  ∀ p ∈ l, F ≤ p.2

theorem AllFuelGe.mono {A : Type} {F1 F2 : Nat} {l : List (A × Nat)}
    (hle : F1 ≤ F2) (h : AllFuelGe F2 l) : AllFuelGe F1 l :=
  fun p hp => Nat.le_trans hle (h p hp)

/-- Simulate `n` steps of `T` on a fuel-padded RWW tape! -/
theorem simulate_tm_steps {Q A : Type} [DecidableEq Q] (T : TM Q A) (n : Nat) :
    ∀ (lg rg : List (A × Nat)) (c : A) (q : Q) (cfgEnd : TMConfig Q A)
      (tail : List (TapeSym (WorkSym Q A))),
      n + 1 ≤ lg.length →
      n ≤ rg.length →
      AllFuelGe (fuelNeed n) lg →
      AllFuelGe (fuelNeed n) rg →
      (∀ z0 rest, tail = z0 :: rest → z0 ≠ .cent) →
      1 ≤ tail.length →
      TMReachN T n { left := lg.map Prod.fst, cur := c, right := rg.map Prod.fst, state := q } cfgEnd →
      ∃ lg' rg' drs,
        1 ≤ lg'.length ∧
        Cycles (buildRWW T)
          (.cent :: .sym .aSent :: (renderLeft lg).map TapeSym.sym ++
            (.sym (.head q c) :: ((renderRight rg).map TapeSym.sym ++ tail)))
          (.cent :: .sym .aSent :: (renderLeft lg').map TapeSym.sym ++
            (.sym (.head cfgEnd.state cfgEnd.cur) :: ((renderRight rg').map TapeSym.sym ++ tail)))
          drs := by
  induction n with
  | zero =>
    intro lg rg c q cfgEnd tail hlg_len _ _ _ _ _ hr
    cases hr
    exact ⟨lg, rg, [], hlg_len, Cycles.nil _⟩
  | succ k ih =>
    intro lg rg c q cfgEnd tail hlg_len hrg_len hlg_f hrg_f htail_nc htail_len hr
    cases hr with
    | @succ _ _ cfgMid _ hstep hrest =>
      rcases hstep with ⟨hne, qn, cw, d, hdel, hmid⟩
      cases d with
      | R =>
        -- Need rg to be nonempty since k + 1 ≤ rg.length
        cases rg with
        | nil => simp at hrg_len
        | cons r0 rgs =>
          rcases r0 with ⟨cR, m⟩
          have hm_ge : 2 * fuelNeed k + 2 ≤ m := hrg_f (cR, m) (List.mem_cons_self ..)
          have hrgs_f : AllFuelGe (fuelNeed k) rgs :=
            AllFuelGe.mono (by simp [fuelNeed]; omega)
              (fun p hp => hrg_f p (List.mem_cons_of_mem _ hp))
          have hlg_fk : AllFuelGe (fuelNeed k) lg :=
            AllFuelGe.mono (by simp [fuelNeed]; omega) hlg_f
          -- Step 1: scan_head_R
          have hm2 : m = (m - 2) + 2 := by omega
          have hc1 : Cycle (buildRWW T)
              (.cent :: .sym .aSent :: (renderLeft lg).map TapeSym.sym ++
                (.sym (.head q c) :: ((renderRight ((cR, m) :: rgs)).map TapeSym.sym ++ tail)))
              (.cent :: .sym .aSent :: (renderLeft lg ++ [WorkSym.cell cw]).map TapeSym.sym ++
                (.sym (.rightM qn) :: (List.replicate (m - 2) (TapeSym.sym WorkSym.fuel) ++
                  (.sym (.cell cR) :: ((renderRight rgs).map TapeSym.sym ++ tail)))))
              (List.replicate (m - 2) (TapeSym.sym WorkSym.fuel) ++
                (TapeSym.sym (WorkSym.cell cR) :: ((renderRight rgs).map TapeSym.sym ++ tail))).length := by
            have hrep : (List.replicate m (WorkSym.fuel : WorkSym Q A)).map TapeSym.sym =
                .sym .fuel :: .sym .fuel :: List.replicate (m - 2) (.sym .fuel) := by
              rw [hm2]
              simp [List.replicate_succ]
            have h := cycle_at_scan T (renderLeft lg) (.sym (.head q c)) (.sym .fuel) (.sym .fuel)
              (List.replicate (m - 2) (.sym .fuel) ++ (.sym (.cell cR) :: ((renderRight rgs).map TapeSym.sym ++ tail)))
              [.sym (.cell cw), .sym (.rightM qn)] (renderLeft_leftOk lg)
              (BuildDelta.scan_head_R q qn c cw hne hdel)
            simpa [renderRight, List.map_append, hrep, List.append_assoc] using h
          -- Step 2: rightM_cross_fuel across (m - 2) fuels
          have hp1 : ∀ x ∈ renderLeft (Q := Q) lg ++ [WorkSym.cell cw], isLeftOk x := by
            intro x hx
            simp only [List.mem_append, List.mem_singleton] at hx
            rcases hx with hx | rfl
            · exact renderLeft_leftOk lg x hx
            · trivial
          obtain ⟨drs2, hcycs2⟩ := rightM_cross_fuel T qn (m - 2) (renderLeft lg ++ [.cell cw])
            (.sym (.cell cR) :: ((renderRight rgs).map TapeSym.sym ++ tail)) hp1
          -- Step 3: land on cell cR (depending on (m - 2) % 2 = 0 or 1)
          let lg1 := (cw, (m - 2) / 2) :: lg
          have hlg1_render : renderLeft (Q := Q) lg ++ [WorkSym.cell cw] ++ List.replicate ((m - 2) / 2) WorkSym.fuel =
              renderLeft lg1 := by
            simp [renderLeft, lg1, List.append_assoc]
          have hlg1_ok : ∀ x ∈ renderLeft (Q := Q) lg1, isLeftOk x := renderLeft_leftOk lg1
          have hstep3 : ∃ d3, Cycle (buildRWW T)
              (.cent :: .sym .aSent :: (renderLeft lg1).map TapeSym.sym ++
                (.sym (.rightM qn) :: (List.replicate ((m - 2) % 2) (.sym .fuel) ++
                  (.sym (.cell cR) :: ((renderRight rgs).map TapeSym.sym ++ tail)))))
              (.cent :: .sym .aSent :: (renderLeft lg1).map TapeSym.sym ++
                (.sym (.head qn cR) :: ((renderRight rgs).map TapeSym.sym ++ tail))) d3 := by
            have hmod : (m - 2) % 2 = 0 ∨ (m - 2) % 2 = 1 := by omega
            rcases hmod with hm0 | hm1
            · rw [hm0]
              simp only [List.replicate_zero, List.nil_append]
              cases hrt : (renderRight rgs).map TapeSym.sym ++ tail with
              | nil =>
                have : 1 ≤ ((renderRight rgs).map TapeSym.sym ++ tail).length := by
                  simp; omega
                rw [hrt] at this; simp at this
              | cons z0 zs0 =>
                have hz0_nc : z0 ≠ .cent := by
                  cases hrgs_eq : renderRight rgs with
                  | nil =>
                    rw [hrgs_eq] at hrt
                    simp at hrt
                    exact htail_nc z0 zs0 hrt
                  | cons u0 us0 =>
                    rw [hrgs_eq] at hrt
                    simp only [List.map_cons, List.cons_append, List.cons.injEq] at hrt
                    rw [← hrt.1]
                    intro h; cases h
                refine ⟨zs0.length, ?_⟩
                have h := cycle_at_scan T (renderLeft lg1) (.sym (.rightM qn)) (.sym (.cell cR)) z0 zs0
                  [.sym (.head qn cR), z0] hlg1_ok (BuildDelta.scan_rightM_cell_adj qn cR z0 hz0_nc)
                simpa [List.append_assoc] using h
            · rw [hm1]
              simp only [List.replicate_one, List.cons_append, List.nil_append]
              refine ⟨((renderRight rgs).map TapeSym.sym ++ tail).length, ?_⟩
              have h := cycle_at_scan T (renderLeft lg1) (.sym (.rightM qn)) (.sym .fuel) (.sym (.cell cR))
                ((renderRight rgs).map TapeSym.sym ++ tail) [.sym (.head qn cR)] hlg1_ok
                (BuildDelta.scan_rightM_cell_fuel qn cR)
              simpa [List.append_assoc] using h
          obtain ⟨d3, hc3⟩ := hstep3
          rw [← hlg1_render] at hc3
          have h123 := (Cycles.single hc1).trans (hcycs2.trans (Cycles.single hc3))
          rw [hlg1_render] at h123
          -- Recurse on remaining k steps
          have hlg1_f : AllFuelGe (fuelNeed k) lg1 := by
            intro p hp
            simp only [lg1, List.mem_cons] at hp
            rcases hp with rfl | hp
            · omega
            · exact hlg_fk p hp
          have hmid' : cfgMid = { left := lg1.map Prod.fst, cur := cR, right := rgs.map Prod.fst, state := qn } := by
            simpa [lg1] using hmid
          rw [hmid'] at hrest
          obtain ⟨lg', rg', drs_rest, hlg'_len, hcycs_rest⟩ := ih lg1 rgs cR qn cfgEnd tail
            (by simp [lg1]; omega) (by simp at hrg_len; omega)
            hlg1_f hrgs_f htail_nc htail_len hrest
          exact ⟨lg', rg', _, hlg'_len, h123.trans hcycs_rest⟩
      | L =>
        -- Need lg to be nonempty since k + 1 ≤ lg.length
        cases lg with
        | nil => simp at hlg_len
        | cons l0 lgs =>
          rcases l0 with ⟨cL, m⟩
          have hm_ge : 2 * fuelNeed k + 2 ≤ m := hlg_f (cL, m) (List.mem_cons_self ..)
          have hlgs_f : AllFuelGe (fuelNeed k) lgs :=
            AllFuelGe.mono (by simp [fuelNeed]; omega)
              (fun p hp => hlg_f p (List.mem_cons_of_mem _ hp))
          have hrg_fk : AllFuelGe (fuelNeed k) rg :=
            AllFuelGe.mono (by simp [fuelNeed]; omega) hrg_f
          -- Step 1: scan_head_L
          have hm2 : m = (m - 2) + 2 := by omega
          have hpre_split : renderLeft (Q := Q) ((cL, m) :: lgs) =
              (renderLeft (Q := Q) lgs ++ [.cell cL] ++ List.replicate (m - 2) .fuel) ++ [.fuel, .fuel] := by
            have : List.replicate m (WorkSym.fuel : WorkSym Q A) =
                List.replicate (m - 2) .fuel ++ [.fuel, .fuel] := by
              have hrep := replicate_add_eq (m - 2) 2 (WorkSym.fuel : WorkSym Q A)
              rw [← hm2] at hrep
              exact hrep
            simp [renderLeft, this, List.append_assoc]
          have hp1_ok : ∀ x ∈ renderLeft (Q := Q) lgs ++ [WorkSym.cell cL] ++ List.replicate (m - 2) WorkSym.fuel,
              isLeftOk x := by
            intro x hx
            simp only [List.mem_append, List.mem_singleton, List.mem_replicate] at hx
            rcases hx with (hx | rfl) | ⟨_, rfl⟩
            · exact renderLeft_leftOk lgs x hx
            · trivial
            · trivial
          have hc1 : Cycle (buildRWW T)
              (.cent :: .sym .aSent :: (renderLeft ((cL, m) :: lgs)).map TapeSym.sym ++
                (.sym (.head q c) :: ((renderRight rg).map TapeSym.sym ++ tail)))
              (.cent :: .sym .aSent :: (renderLeft lgs ++ [WorkSym.cell cL] ++ List.replicate (m - 2) WorkSym.fuel).map TapeSym.sym ++
                (.sym (.leftM qn) :: (.sym (.cell cw) :: ((renderRight rg).map TapeSym.sym ++ tail))))
              ((renderRight rg).map TapeSym.sym ++ tail).length := by
            rw [hpre_split]
            have h := cycle_at_scan T (renderLeft lgs ++ [WorkSym.cell cL] ++ List.replicate (m - 2) WorkSym.fuel)
              (.sym .fuel) (.sym .fuel) (.sym (.head q c))
              ((renderRight rg).map TapeSym.sym ++ tail)
              [.sym (.leftM qn), .sym (.cell cw)] hp1_ok
              (BuildDelta.scan_head_L q qn c cw hne hdel)
            simpa [List.map_append, List.append_assoc] using h
          -- Step 2: leftM_cross_fuel across (m - 2) fuels
          have hp2_ok : ∀ x ∈ renderLeft (Q := Q) lgs ++ [.cell cL], isLeftOk x := by
            intro x hx
            simp only [List.mem_append, List.mem_singleton] at hx
            rcases hx with hx | rfl
            · exact renderLeft_leftOk lgs x hx
            · trivial
          obtain ⟨drs2, hcycs2⟩ := leftM_cross_fuel T qn (m - 2) (renderLeft lgs ++ [WorkSym.cell cL])
            (.sym (.cell cw) :: ((renderRight rg).map TapeSym.sym ++ tail)) hp2_ok
          -- Step 3: land on cell cL
          let rg1 := (cw, (m - 2) / 2) :: rg
          have hrg1_render : List.replicate ((m - 2) / 2) (TapeSym.sym WorkSym.fuel) ++
              (.sym (.cell cw) :: ((renderRight rg).map TapeSym.sym ++ tail)) =
              (renderRight rg1).map TapeSym.sym ++ tail := by
            simp [renderRight, rg1, List.map_append, List.append_assoc]
          have hstep3 : ∃ d3, Cycle (buildRWW T)
              (.cent :: .sym .aSent :: (renderLeft lgs ++ [WorkSym.cell cL] ++
                  List.replicate ((m - 2) % 2) WorkSym.fuel).map TapeSym.sym ++
                (.sym (.leftM qn) :: ((renderRight rg1).map TapeSym.sym ++ tail)))
              (.cent :: .sym .aSent :: (renderLeft lgs).map TapeSym.sym ++
                (.sym (.head qn cL) :: ((renderRight rg1).map TapeSym.sym ++ tail))) d3 := by
            have hmod : (m - 2) % 2 = 0 ∨ (m - 2) % 2 = 1 := by omega
            rcases hmod with hm0 | hm1
            · rw [hm0]
              simp only [List.replicate_zero, List.append_nil]
              -- Case-split on whether `renderLeft lgs` is empty (use aSent!) or nonempty (use last element!)
              cases hrl : renderLeft lgs with
              | nil =>
                refine ⟨((renderRight rg1).map TapeSym.sym ++ tail).length, ?_⟩
                refine ⟨.qScan, [.cent],
                  .sym .aSent :: .sym (.cell cL) :: .sym (.leftM qn) ::
                    ((renderRight rg1).map TapeSym.sym ++ tail),
                  [.sym .aSent, .sym (.head qn cL)], ?_, ?_, ?_, ?_⟩
                · exact MVRSteps.step (by intro h; cases h)
                    (BuildDelta.q0_start (.sym (.cell cL))) (MVRSteps.refl _ _ _)
                · simpa [buildRWW] using BuildDelta.scan_leftM_cell_adj .aSent qn cL trivial
                · simp [buildRWW]
                · simp [buildRWW]
              | cons u0 us0 =>
                obtain ⟨preL, xL, heqL⟩ := exists_snoc_of_ne_nil (show (u0 :: us0) ≠ [] by simp)
                have hxL_ok : isLeftOk xL := by
                  have hmem : xL ∈ renderLeft lgs := by rw [hrl, heqL]; simp
                  exact renderLeft_leftOk lgs xL hmem
                have hpreL_ok : ∀ x ∈ preL, isLeftOk x := by
                  intro x hx
                  have hmem : x ∈ renderLeft lgs := by
                    rw [hrl, heqL]; exact List.mem_append_left _ hx
                  exact renderLeft_leftOk lgs x hmem
                refine ⟨((renderRight rg1).map TapeSym.sym ++ tail).length, ?_⟩
                have h := cycle_at_scan T preL (.sym xL) (.sym (.cell cL)) (.sym (.leftM qn))
                  ((renderRight rg1).map TapeSym.sym ++ tail)
                  [.sym xL, .sym (.head qn cL)] hpreL_ok
                  (BuildDelta.scan_leftM_cell_adj xL qn cL hxL_ok)
                simpa [heqL, List.map_append, List.append_assoc] using h
            · rw [hm1]
              simp only [List.replicate_one]
              refine ⟨((renderRight rg1).map TapeSym.sym ++ tail).length, ?_⟩
              have h := cycle_at_scan T (renderLeft lgs) (.sym (.cell cL)) (.sym .fuel) (.sym (.leftM qn))
                ((renderRight rg1).map TapeSym.sym ++ tail)
                [.sym (.head qn cL)] (renderLeft_leftOk lgs)
                (BuildDelta.scan_leftM_cell_fuel qn cL)
              simpa [List.map_append, List.append_assoc] using h
          obtain ⟨d3, hc3⟩ := hstep3
          rw [hrg1_render] at hcycs2
          have h123 := (Cycles.single hc1).trans (hcycs2.trans (Cycles.single hc3))
          -- Recurse on remaining k steps
          have hrg1_f : AllFuelGe (fuelNeed k) rg1 := by
            intro p hp
            simp only [rg1, List.mem_cons] at hp
            rcases hp with rfl | hp
            · omega
            · exact hrg_fk p hp
          have hmid' : cfgMid = { left := lgs.map Prod.fst, cur := cL, right := rg1.map Prod.fst, state := qn } := by
            simpa [rg1] using hmid
          rw [hmid'] at hrest
          obtain ⟨lg', rg', drs_rest, hlg'_len, hcycs_rest⟩ := ih lgs rg1 cL qn cfgEnd tail
            (by simp at hlg_len; omega) (by simp [rg1]; omega)
            hlgs_f hrg1_f htail_nc htail_len hrest
          exact ⟨lg', rg', _, hlg'_len, h123.trans hcycs_rest⟩

/-- Build the witness input word `w_N ∈ InputSym*` for a halting TM `T` (halting in `n` steps). -/
def witnessWord (n c : Nat) : List InputSym :=
  let F := fuelNeed n
  let block := [InputSym.blankCell] ++ List.replicate F InputSym.fuel
  let leftPart := (List.replicate (n + 1) block).flatten
  let rightBlock := List.replicate F InputSym.fuel ++ [InputSym.blankCell]
  let rightPart := (List.replicate (n + 1) rightBlock).flatten
  [InputSym.aSent] ++ leftPart ++ [InputSym.fuel, InputSym.s0] ++ rightPart ++
    [InputSym.hash] ++ List.replicate (c + 1) InputSym.pad ++ [InputSym.qEnd]

theorem map_embed_leftPart {Q A : Type} (T : TM Q A) (k F : Nat) :
    ((List.replicate k ([InputSym.blankCell] ++ List.replicate F InputSym.fuel)).flatten).map
      (embedSym T) = renderLeft (List.replicate k (T.blank, F)) := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.map_append, List.map_cons,
      List.map_nil, embedSym, renderLeft, List.map_replicate]
    rw [ih]
    -- Both sides are copies of `[.cell T.blank] ++ replicate F .fuel`
    have hcomm : ∀ j,
        ([WorkSym.cell T.blank] ++ List.replicate F .fuel) ++
          renderLeft (Q := Q) (List.replicate j (T.blank, F)) =
        renderLeft (List.replicate j (T.blank, F)) ++
          [.cell T.blank] ++ List.replicate F .fuel := by
      intro j
      induction j with
      | zero => simp [renderLeft]
      | succ j' ihj =>
        simp only [List.replicate_succ, renderLeft]
        have h1 : ([WorkSym.cell T.blank] ++ List.replicate F WorkSym.fuel) ++
            (renderLeft (Q := Q) (List.replicate j' (T.blank, F)) ++ [WorkSym.cell T.blank] ++ List.replicate F WorkSym.fuel) =
            (([WorkSym.cell T.blank] ++ List.replicate F WorkSym.fuel) ++
              renderLeft (Q := Q) (List.replicate j' (T.blank, F))) ++
              ([WorkSym.cell T.blank] ++ List.replicate F WorkSym.fuel) := by
          simp [List.append_assoc]
        rw [h1, ihj]
        simp [List.append_assoc]
    simpa [List.append_assoc] using hcomm m

theorem map_embed_rightPart {Q A : Type} (T : TM Q A) (k F : Nat) :
    ((List.replicate k (List.replicate F InputSym.fuel ++ [InputSym.blankCell])).flatten).map
      (embedSym T) = renderRight (List.replicate k (T.blank, F)) := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.map_append, List.map_cons,
      List.map_nil, embedSym, renderRight, List.map_replicate]
    rw [ih]

/-- Main Completeness Theorem: if `T` halts on the blank tape, then for EVERY `c : Nat`,
    there exists an input word `w ∈ InputSym*` and an ACCEPTING computation of `buildRWW T`
    starting from `initTape (buildRWW T) w` that violates weak `c`-monotonicity! -/
theorem halts_implies_accepting_violation {Q A : Type} [DecidableEq Q] (T : TM Q A)
    (hhalts : TMHalts T) (c : Nat) :
    ∃ (w : List InputSym) (t : List (TapeSym (WorkSym Q A))) (drs : List Nat),
      Cycles (buildRWW T) (initTape (buildRWW T) w) t drs ∧
      AcceptsTail (buildRWW T) t ∧
      ¬ WeaklyCMonotoneSeq c drs := by
  rcases hhalts with ⟨cfg0, hreach, hst0⟩
  obtain ⟨n, hreachN⟩ := hreach.to_reachN
  let F := fuelNeed n
  let lg0 := List.replicate (n + 1) (T.blank, F)
  let rg0 := List.replicate (n + 1) (T.blank, F)
  have heq0 : ConfigEquiv T (TMConfig.init T)
      { left := lg0.map Prod.fst, cur := T.blank, right := rg0.map Prod.fst, state := T.q_init } := by
    refine ⟨rfl, rfl, ?_, ?_⟩
    · apply SameTape.nil_of_all_blank
      intro x hx
      simp [lg0] at hx
      exact hx
    · apply SameTape.nil_of_all_blank
      intro x hx
      simp [rg0] at hx
      exact hx
  obtain ⟨cfgEnd, hreachEnd, heqEnd⟩ := TMReachN_respects_equiv heq0 hreachN
  have hstEnd : cfgEnd.state = T.q_halt := heqEnd.1.symm.trans hst0
  let tail : List (TapeSym (WorkSym Q A)) :=
    .sym .hash :: List.replicate (c + 1) (.sym .pad) ++ [.sym .qEnd, .dollar]
  let w := witnessWord n c
  -- Step 0: activate s0 -> head T.q_init T.blank (using the fuel right before s0)
  have hinit_eq : initTape (buildRWW T) w =
      .cent :: .sym .aSent :: (renderLeft lg0).map TapeSym.sym ++
        (.sym .fuel :: .sym .s0 :: ((renderRight rg0).map TapeSym.sym ++ tail)) := by
    simp only [initTape, buildRWW, w, witnessWord, tail, lg0, rg0, F]
    rw [← map_embed_leftPart T (n + 1) (fuelNeed n),
        ← map_embed_rightPart T (n + 1) (fuelNeed n)]
    simp [embedSym, List.map_append, List.map_replicate, List.append_assoc]
  -- Since lg0 has length n + 1 ≥ 1, renderLeft lg0 is nonempty, so we can grab its last symbol x0
  have hrl_ne : renderLeft (Q := Q) lg0 ≠ [] := by
    simp [lg0, List.replicate_succ, renderLeft]
  obtain ⟨pre0, x0, hlast0⟩ := exists_snoc_of_ne_nil hrl_ne
  have hx0_ok : isLeftOk x0 := renderLeft_leftOk lg0 x0 (by rw [hlast0]; simp)
  have hpre0_ok : ∀ x ∈ pre0, isLeftOk x := by
    intro x hx
    exact renderLeft_leftOk lg0 x (by rw [hlast0]; exact List.mem_append_left _ hx)
  have hc0 : Cycle (buildRWW T)
      (initTape (buildRWW T) w)
      (.cent :: .sym .aSent :: (renderLeft lg0).map TapeSym.sym ++
        (.sym (.head T.q_init T.blank) :: ((renderRight rg0).map TapeSym.sym ++ tail)))
      ((renderRight rg0).map TapeSym.sym ++ tail).length := by
    rw [hinit_eq]
    have h := cycle_at_scan T pre0 (.sym x0) (.sym .fuel) (.sym .s0)
      ((renderRight rg0).map TapeSym.sym ++ tail)
      [.sym x0, .sym (.head T.q_init T.blank)] hpre0_ok (BuildDelta.scan_s0 x0 hx0_ok)
    simpa [hlast0, List.map_append, List.append_assoc] using h
  -- Step 1: simulate n steps of T to reach head T.q_halt cfgEnd.cur
  obtain ⟨lg', rg', drs_sim, hlg'_len, hcycs_sim⟩ := simulate_tm_steps T n lg0 rg0 T.blank T.q_init cfgEnd tail
    (by simp [lg0]) (by simp [rg0])
    (fun p hp => by simp [lg0] at hp; rw [hp]; exact Nat.le_refl _)
    (fun p hp => by simp [rg0] at hp; rw [hp]; exact Nat.le_refl _)
    (fun z0 rest h => by simp [tail] at h; rw [← h.1]; intro hc; cases hc)
    (by simp [tail])
    hreachEnd
  rw [hstEnd] at hcycs_sim
  -- Step 2: Branch 1 (qHunt) -> rewrites (pad, qEnd, $) -> (pad, $) with dr1 = 0!
  let u_mid : List (WorkSym Q A) :=
    renderRight rg' ++ [.hash] ++ List.replicate c .pad
  have htail_split : (renderRight rg').map TapeSym.sym ++ tail =
      u_mid.map TapeSym.sym ++ [.sym .pad, .sym .qEnd, .dollar] := by
    have hrep_pad : List.replicate (c + 1) (TapeSym.sym (WorkSym.pad : WorkSym Q A)) =
        List.replicate c (.sym .pad) ++ [.sym .pad] := by
      rw [replicate_add_eq c 1 (TapeSym.sym WorkSym.pad)]; rfl
    simp [u_mid, tail, hrep_pad, List.map_append, List.map_replicate, List.append_assoc]
  have hc_right : Cycle (buildRWW T)
      (.cent :: .sym .aSent :: (renderLeft lg').map TapeSym.sym ++
        (.sym (.head T.q_halt cfgEnd.cur) :: ((renderRight rg').map TapeSym.sym ++ tail)))
      (.cent :: .sym .aSent :: (renderLeft lg').map TapeSym.sym ++
        (.sym (.head T.q_halt cfgEnd.cur) :: (u_mid.map TapeSym.sym ++ [.sym .pad, .dollar])))
      0 := by
    rw [htail_split]
    have h_mvr1 : MVRSteps (buildRWW T) .q0 []
        (.cent :: .sym .aSent :: (renderLeft lg').map TapeSym.sym ++
          (.sym (.head T.q_halt cfgEnd.cur) :: (u_mid.map TapeSym.sym ++ [.sym .pad, .sym .qEnd, .dollar])))
        .qScan (.cent :: .sym .aSent :: (renderLeft lg').map TapeSym.sym)
        (.sym (.head T.q_halt cfgEnd.cur) :: (u_mid.map TapeSym.sym ++ [.sym .pad, .sym .qEnd, .dollar])) :=
      mvr_from_q0_scan T (renderLeft lg') _ (renderLeft_leftOk lg') (by simp)
    have h_mvr2 : MVRSteps (buildRWW T) .qScan
        (.cent :: .sym .aSent :: (renderLeft lg').map TapeSym.sym)
        (.sym (.head T.q_halt cfgEnd.cur) :: (u_mid.map TapeSym.sym ++ [.sym .pad, .sym .qEnd, .dollar]))
        .qHunt (.cent :: .sym .aSent :: (renderLeft lg').map TapeSym.sym ++ [.sym (.head T.q_halt cfgEnd.cur)])
        (u_mid.map TapeSym.sym ++ [.sym .pad, .sym .qEnd, .dollar]) := by
      cases hu : u_mid.map TapeSym.sym ++ [.sym .pad, .sym .qEnd, .dollar] with
      | nil => simp at hu
      | cons w2 rest2 =>
        cases rest2 with
        | nil =>
          have : 3 ≤ (u_mid.map TapeSym.sym ++ [TapeSym.sym WorkSym.pad, TapeSym.sym WorkSym.qEnd, TapeSym.dollar]).length := by
            simp
          rw [hu] at this; simp at this
        | cons w3 rest3 =>
          exact MVRSteps.step (by intro h; cases h)
            (BuildDelta.scan_halt_hunt cfgEnd.cur w2 w3) (MVRSteps.refl _ _ _)
    have h_mvr3 := mvr_hunt_syms T
      (.cent :: .sym .aSent :: (renderLeft lg').map TapeSym.sym ++ [.sym (.head T.q_halt cfgEnd.cur)])
      u_mid [.sym .pad, .sym .qEnd, .dollar]
    refine ⟨.qHunt,
      .cent :: .sym .aSent :: (renderLeft lg').map TapeSym.sym ++
        [.sym (.head T.q_halt cfgEnd.cur)] ++ u_mid.map TapeSym.sym,
      [.sym .pad, .sym .qEnd, .dollar], [.sym .pad, .dollar],
      h_mvr1.trans (h_mvr2.trans h_mvr3),
      by simpa [buildRWW] using BuildDelta.qHunt_rewrite,
      by simp [buildRWW, List.append_assoc],
      by simp [buildRWW]⟩
  -- Step 3: Branch 2 (scan_halt_rewrite) -> rewrites (x, head q_halt, z) -> (okPrime, z) with dr2 ≥ c + 1!
  let post_syms : List (WorkSym Q A) := u_mid ++ [.pad]
  have hpost_eq : u_mid.map TapeSym.sym ++ [.sym .pad, .dollar] =
      post_syms.map TapeSym.sym ++ [.dollar] := by
    simp [post_syms, List.map_append, List.append_assoc]
  have hpost_len : c + 2 ≤ post_syms.length := by
    simp only [post_syms, u_mid, List.length_append, List.length_singleton, List.length_replicate]
    omega
  cases hps : post_syms with
  | nil => simp [hps] at hpost_len
  | cons z0 zs0 =>
    have hzs0_len : c + 1 ≤ zs0.length := by
      simp [hps] at hpost_len; omega
    -- Case-split on whether `renderLeft lg'` is empty or nonempty to grab the symbol before `head q_halt`
    have hstep_left : ∃ tFinal,
        Cycle (buildRWW T)
          (.cent :: .sym .aSent :: (renderLeft lg').map TapeSym.sym ++
            (.sym (.head T.q_halt cfgEnd.cur) :: (u_mid.map TapeSym.sym ++ [.sym .pad, .dollar])))
          tFinal (zs0.map TapeSym.sym ++ [TapeSym.dollar]).length ∧
        AcceptsTail (buildRWW T) tFinal := by
      rw [hpost_eq, hps]
      simp only [List.map_cons, List.cons_append]
      cases hrl' : renderLeft lg' with
      | nil =>
        exfalso
        cases lg' with
        | nil => simp at hlg'_len
        | cons cm rest =>
          rcases cm with ⟨c1, m1⟩
          simp [renderLeft] at hrl'
      | cons u0 us0 =>
        obtain ⟨preL, xL, hlast⟩ := exists_snoc_of_ne_nil (show (u0 :: us0) ≠ [] by simp)
        have hxL_ok : isLeftOk xL := by
          have hmem : xL ∈ renderLeft lg' := by rw [hrl', hlast]; simp
          exact renderLeft_leftOk lg' xL hmem
        have hpreL_ok : ∀ x ∈ preL, isLeftOk x := by
          intro x hx
          have hmem : x ∈ renderLeft lg' := by
            rw [hrl', hlast]; exact List.mem_append_left _ hx
          exact renderLeft_leftOk lg' x hmem
        refine ⟨.cent :: .sym .aSent :: preL.map TapeSym.sym ++
            [.sym .okPrime, .sym z0] ++ (zs0.map TapeSym.sym ++ [.dollar]), ?_, ?_⟩
        · have h := cycle_at_scan T preL (.sym xL) (.sym (.head T.q_halt cfgEnd.cur)) (.sym z0)
            (zs0.map TapeSym.sym ++ [.dollar]) [.sym .okPrime, .sym z0] hpreL_ok
            (BuildDelta.scan_halt_rewrite xL cfgEnd.cur (.sym z0) hxL_ok (by intro h; cases h))
          simpa [hlast, List.map_append, List.append_assoc] using h
        · have h_mvr1 := mvr_from_q0_scan T preL
            (.sym .okPrime :: .sym z0 :: (zs0.map TapeSym.sym ++ [.dollar])) hpreL_ok (by simp)
          have h_mvr2 : MVRSteps (buildRWW T) .qScan
              (.cent :: .sym .aSent :: preL.map TapeSym.sym)
              (.sym .okPrime :: .sym z0 :: (zs0.map TapeSym.sym ++ [.dollar]))
              .qAcc (.cent :: .sym .aSent :: preL.map TapeSym.sym ++ [.sym .okPrime])
              (.sym z0 :: (zs0.map TapeSym.sym ++ [.dollar])) := by
            cases hzs : zs0.map TapeSym.sym ++ [.dollar] with
            | nil => simp at hzs
            | cons w3 rest3 =>
              exact MVRSteps.step (by intro h; cases h)
                (BuildDelta.scan_okPrime (.sym z0) w3) (MVRSteps.refl _ _ _)
          have h_mvr3 := mvr_acc_syms T
            (.cent :: .sym .aSent :: preL.map TapeSym.sym ++ [.sym .okPrime]) (z0 :: zs0)
          refine ⟨.qAcc,
            .cent :: .sym .aSent :: preL.map TapeSym.sym ++ [.sym .okPrime] ++ (z0 :: zs0).map TapeSym.sym,
            [.dollar], ?_, by simpa [buildRWW] using BuildDelta.qAcc_accept⟩
          have hcomb := h_mvr1.trans (h_mvr2.trans h_mvr3)
          simpa [buildRWW, List.map_cons, List.cons_append, List.append_assoc] using hcomb
    obtain ⟨tFinal, hc_left, hacc⟩ := hstep_left
    let drs_pre := ((renderRight rg0).map TapeSym.sym ++ tail).length :: drs_sim
    let d2 := (zs0.map TapeSym.sym ++ [TapeSym.dollar]).length
    have hfull : Cycles (buildRWW T) (initTape (buildRWW T) w) tFinal
        (drs_pre ++ [0, d2]) := by
      have h01 := (Cycles.single hc0).trans hcycs_sim
      have h23 := Cycles.cons hc_right (Cycles.single hc_left)
      simpa [drs_pre, d2] using h01.trans h23
    have hgt : 0 + c < d2 := by
      simp only [d2, List.length_append, List.length_map, List.length_singleton]
      omega
    exact ⟨w, tFinal, drs_pre ++ [0, d2], hfull, hacc,
      WeaklyCMonotoneSeq.not_of_adj hgt⟩

/-- Main Completeness Theorem: if `T` halts on the blank tape, then `buildRWW T`
    is NOT weakly `c`-monotone for ANY `c : Nat`. -/
theorem halts_implies_not_weakly_c_monotone {Q A : Type} [DecidableEq Q] (T : TM Q A)
    (hhalts : TMHalts T) (c : Nat) : ¬ IsWeaklyCMonotone (buildRWW T) c := by
  intro hmono
  obtain ⟨w, t, drs, hcycs, _, hnot⟩ := halts_implies_accepting_violation T hhalts c
  exact hnot (hmono w t drs hcycs)

/-! ## Section 6: Exact Many-One Reduction Corollaries -/

/-- Exact characterization for every fixed `c ≥ 1`:
    `buildRWW T` is weakly `c`-monotone iff `T` does NOT halt on the blank tape. -/
theorem weakly_c_monotone_iff_not_halts {Q A : Type} [DecidableEq Q] (T : TM Q A)
    (c : Nat) (hc : 1 ≤ c) :
    IsWeaklyCMonotone (buildRWW T) c ↔ ¬ TMHalts T := by
  constructor
  · intro hmono hhalts
    exact halts_implies_not_weakly_c_monotone T hhalts c hmono
  · intro hnohalt
    exact IsWeaklyCMonotone.mono hc (not_halts_implies_weakly_1_monotone T hnohalt)

/-- Exact characterization for general weak monotonicity:
    `buildRWW T` is weakly monotone iff `T` does NOT halt on the blank tape. -/
theorem weakly_monotone_iff_not_halts {Q A : Type} [DecidableEq Q] (T : TM Q A) :
    IsWeaklyMonotone (buildRWW T) ↔ ¬ TMHalts T := by
  constructor
  · rintro ⟨c, hmono⟩ hhalts
    exact halts_implies_not_weakly_c_monotone T hhalts c hmono
  · intro hnohalt
    exact ⟨1, not_halts_implies_weakly_1_monotone T hnohalt⟩

/-- Undecidability reduction (weak `c`-monotonicity, `c ≥ 1`):
    any decider for weak `c`-monotonicity of RWW-automata yields a decider for `TMHalts`. -/
theorem undecidability_reduction_weak_c_monotone {Q A : Type} [DecidableEq Q]
    (c : Nat) (hc : 1 ≤ c)
    (dec : RWWAutomaton AutState InputSym (WorkSym Q A) → Bool)
    (hdec : ∀ M, dec M = true ↔ IsWeaklyCMonotone M c) :
    ∀ T : TM Q A, (!dec (buildRWW T)) = true ↔ TMHalts T := by
  intro T
  have h1 : dec (buildRWW T) = true ↔ ¬ TMHalts T :=
    (hdec (buildRWW T)).trans (weakly_c_monotone_iff_not_halts T c hc)
  cases hd : dec (buildRWW T) with
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, false_iff]
    exact h1.mp hd
  | false =>
    simp only [Bool.not_false, true_iff]
    exact Classical.byContradiction fun hnh => by
      have ht := h1.mpr hnh
      rw [hd] at ht
      cases ht

/-- Undecidability reduction (general weak monotonicity):
    any decider for weak monotonicity of RWW-automata yields a decider for `TMHalts`. -/
theorem undecidability_reduction_weak_monotone {Q A : Type} [DecidableEq Q]
    (dec : RWWAutomaton AutState InputSym (WorkSym Q A) → Bool)
    (hdec : ∀ M, dec M = true ↔ IsWeaklyMonotone M) :
    ∀ T : TM Q A, (!dec (buildRWW T)) = true ↔ TMHalts T := by
  intro T
  have h1 : dec (buildRWW T) = true ↔ ¬ TMHalts T :=
    (hdec (buildRWW T)).trans (weakly_monotone_iff_not_halts T)
  cases hd : dec (buildRWW T) with
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, false_iff]
    exact h1.mp hd
  | false =>
    simp only [Bool.not_false, true_iff]
    exact Classical.byContradiction fun hnh => by
      have ht := h1.mpr hnh
      rw [hd] at ht
      cases ht

end RestartingAutomata

#print axioms RestartingAutomata.not_halts_implies_weakly_1_monotone
#print axioms RestartingAutomata.halts_implies_accepting_violation
#print axioms RestartingAutomata.halts_implies_not_weakly_c_monotone
#print axioms RestartingAutomata.weakly_c_monotone_iff_not_halts
#print axioms RestartingAutomata.weakly_monotone_iff_not_halts
#print axioms RestartingAutomata.undecidability_reduction_weak_c_monotone
#print axioms RestartingAutomata.undecidability_reduction_weak_monotone
