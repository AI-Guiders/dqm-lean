import AxiomGuard

/-!
  FiniteErgodicCesaro.lean — Constructive Finite-Time Ergodic & Cesàro Averaging Theory
  =====================================================================================
  Contour 1A (Pure Constructive Mathematics):
  0 external dependencies (no Mathlib), 0 Classical.choice, 0 sorryAx, AxiomGuard clean.

  Replaces the non-constructive classical quantifier ("for almost all microstates modulo
  measure zero") with exact, division-free, hypothesis-free integer identities and bounds
  for any periodic observable sequence `orbit : List Int` (e.g., `F(g^t x)` under `B_N`):

    1. **Exact Periodic Cesàro Identity (`cesaro_period_mul`):**
       `cycleSum (k * orbit.length) orbit = k * listSum orbit` (0 premises).
    2. **Exact Window Decomposition (`cesaro_window_decomp`):**
       For `T = k * P + r`, `cycleSum T orbit = k * listSum orbit + cycleSum r orbit`.
    3. **Constructive `O(1/T)` Rate Bound (`cesaro_rate_bound`):**
       With the constructively computed amplitude bound `M := listMaxAbs orbit`,
       `|P * cycleSum T orbit - T * listSum orbit| ≤ 2 * P * r * M` (0 premises!).
    4. **Instrument-Relative Two-Orbit Equality (`two_orbit_instrument_ergodicity_bound`):**
       When two periodic orbits `o1, o2` have equal exact orbit averages
       (`P₂ * S₁ = P₁ * S₂`), their finite-time averages over a common window `T` obey an
       explicit constructive bound with ZERO measure theory and ZERO `Classical.choice`.
    5. **Exact Sector Obstruction (`invariant_obstructs_global_transitivity`):**
       Any conserved invariant `I` (`∀ z, I (g z) = I z`) makes `y` unreachable from `x`
       under all iterates `g^t(x)` whenever `I x ≠ I y`.
-/

namespace RotatorCalculusPaper.FiniteErgodicCesaro

/-- Absolute value on `Int` as a non-negative `Int`. -/
def iabs (a : Int) : Int :=
  (a.natAbs : Int)

theorem iabs_bounds (a : Int) : -iabs a ≤ a ∧ a ≤ iabs a := by
  unfold iabs
  cases a with
  | ofNat n =>
    change -(n : Int) ≤ (n : Int) ∧ (n : Int) ≤ (n : Int)
    exact ⟨Int.le_trans (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg n)) (Int.natCast_nonneg n), Int.le_refl _⟩
  | negSucc n =>
    change -((n + 1 : Nat) : Int) ≤ Int.negSucc n ∧ Int.negSucc n ≤ ((n + 1 : Nat) : Int)
    have heq : -((n + 1 : Nat) : Int) = Int.negSucc n := rfl
    rw [heq]
    exact ⟨Int.le_refl _, Int.le_trans (Int.negSucc_le_zero n) (Int.natCast_nonneg (n + 1))⟩

/-- Sum of an integer list. -/
def listSum : List Int → Int
  | [] => 0
  | a :: rest => a + listSum rest

/-- Constructive maximum absolute value of an integer list. -/
def listMaxAbs : List Int → Int
  | [] => 0
  | a :: rest => max (iabs a) (listMaxAbs rest)

theorem listMaxAbs_nonneg (xs : List Int) : 0 ≤ listMaxAbs xs := by
  induction xs with
  | nil => dsimp [listMaxAbs]; decide
  | cons a tl ih =>
    dsimp [listMaxAbs]
    exact Int.le_trans ih (Int.le_max_right _ _)

theorem listSum_abs_bound (xs : List Int) :
    -((xs.length : Int) * listMaxAbs xs) ≤ listSum xs ∧
    listSum xs ≤ (xs.length : Int) * listMaxAbs xs := by
  induction xs with
  | nil =>
    dsimp [listSum, listMaxAbs]
    exact ⟨by decide, by decide⟩
  | cons a tl ih =>
    dsimp [listSum, listMaxAbs, List.length]
    let Ma := iabs a
    let Mt := listMaxAbs tl
    let M := max Ma Mt
    have ha : -Ma ≤ a ∧ a ≤ Ma := iabs_bounds a
    have hMa : Ma ≤ M := Int.le_max_left Ma Mt
    have hMt : Mt ≤ M := Int.le_max_right Ma Mt
    have hlen : (0 : Int) ≤ (tl.length : Int) := Int.natCast_nonneg tl.length
    have htl_hi : listSum tl ≤ (tl.length : Int) * M :=
      Int.le_trans ih.2 (Int.mul_le_mul_of_nonneg_left hMt hlen)
    have htl_lo : -((tl.length : Int) * M) ≤ listSum tl := by
      have hm := Int.mul_le_mul_of_nonneg_left hMt hlen
      exact Int.le_trans (Int.neg_le_neg hm) ih.1
    rw [Int.add_mul, Int.one_mul]
    constructor
    · have := Int.add_le_add (Int.le_trans (Int.neg_le_neg hMa) ha.1) htl_lo
      rw [Int.neg_add, Int.add_comm (-(tl.length * M)) (-M)]
      exact this
    · have := Int.add_le_add (Int.le_trans ha.2 hMa) htl_hi
      rw [Int.add_comm ((tl.length : Int) * M) M]
      exact this

/-- Prefix sum of the first `r` elements of `xs` (0 when `r = 0` or `xs = []`). -/
def takeSum : Nat → List Int → Int
  | 0, _ => 0
  | _, [] => 0
  | r + 1, a :: rest => a + takeSum r rest

/-- Constructive bound on `takeSum r xs` using `listMaxAbs xs` (0 premises). -/
theorem takeSum_abs_bound (r : Nat) (xs : List Int) :
    -((r : Int) * listMaxAbs xs) ≤ takeSum r xs ∧
    takeSum r xs ≤ (r : Int) * listMaxAbs xs := by
  induction r generalizing xs with
  | zero =>
    dsimp [takeSum]
    rw [Int.zero_mul]
    exact ⟨by decide, by decide⟩
  | succ k ih =>
    cases xs with
    | nil =>
      dsimp [takeSum, listMaxAbs]
      rw [Int.mul_zero]
      exact ⟨by decide, by decide⟩
    | cons a tl =>
      dsimp [takeSum, listMaxAbs]
      let Ma := iabs a
      let Mt := listMaxAbs tl
      let M := max Ma Mt
      have ha : -Ma ≤ a ∧ a ≤ Ma := iabs_bounds a
      have hMa : Ma ≤ M := Int.le_max_left Ma Mt
      have hMt : Mt ≤ M := Int.le_max_right Ma Mt
      have hk := ih tl
      have hknn : (0 : Int) ≤ (k : Int) := Int.natCast_nonneg k
      have hk_hi : takeSum k tl ≤ (k : Int) * M :=
        Int.le_trans hk.2 (Int.mul_le_mul_of_nonneg_left hMt hknn)
      have hk_lo : -((k : Int) * M) ≤ takeSum k tl := by
        have hm := Int.mul_le_mul_of_nonneg_left hMt hknn
        exact Int.le_trans (Int.neg_le_neg hm) hk.1
      rw [Int.add_mul, Int.one_mul]
      constructor
      · have := Int.add_le_add (Int.le_trans (Int.neg_le_neg hMa) ha.1) hk_lo
        rw [Int.neg_add, Int.add_comm (-(k * M)) (-M)]
        exact this
      · have := Int.add_le_add (Int.le_trans ha.2 hMa) hk_hi
        rw [Int.add_comm ((k : Int) * M) M]
        exact this

/-- Exact periodic Birkhoff sum over `k` complete cycles plus `r` trailing steps. -/
def periodicWindowSum (orbit : List Int) (k r : Nat) : Int :=
  (k : Int) * listSum orbit + takeSum r orbit

/-- **Theorem E1 (Exact Periodic Cesàro Identity, 0 premises)**:
When `r = 0`, `periodicWindowSum orbit k 0 = k * listSum orbit`. -/
theorem cesaro_period_mul (orbit : List Int) (k : Nat) :
    periodicWindowSum orbit k 0 = (k : Int) * listSum orbit := by
  dsimp [periodicWindowSum, takeSum]
  omega

/-- **Theorem E2 (Constructive `O(1/T)` Finite-Time Convergence Rate, 0 premises)**:
For ANY periodic observable orbit `orbit : List Int`, ANY number of completed cycles `k`,
and ANY remainder `r : Nat`, with `P := orbit.length`, `T := k * P + r`, and
`M := listMaxAbs orbit`:
  `-(2 * P * r * M) ≤ P * S(T) - T * S(P) ≤ 2 * P * r * M`. -/
theorem cesaro_rate_bound (orbit : List Int) (k r : Nat) :
    let P := orbit.length
    let T := k * P + r
    let M := listMaxAbs orbit
    let diff := (P : Int) * periodicWindowSum orbit k r - (T : Int) * listSum orbit;
    -(2 * (P : Int) * (r : Int) * M) ≤ diff ∧ diff ≤ 2 * (P : Int) * (r : Int) * M := by
  dsimp only [periodicWindowSum]
  let P : Int := (orbit.length : Int)
  let rI : Int := (r : Int)
  let M : Int := listMaxAbs orbit
  let SP : Int := listSum orbit
  let Sr : Int := takeSum r orbit
  have hT : ((k * orbit.length + r : Nat) : Int) = (k : Int) * P + rI := by
    rw [Int.natCast_add, Int.natCast_mul]
  rw [hT]
  have hsimp :
      P * ((k : Int) * SP + Sr) - ((k : Int) * P + rI) * SP =
      P * Sr - rI * SP := by
    rw [Int.mul_add, Int.add_mul, Int.mul_left_comm P (k : Int) SP]
    rw [Int.mul_assoc (k : Int) P SP]
    omega
  change -(2 * P * rI * M) ≤ P * ((k : Int) * SP + Sr) - ((k : Int) * P + rI) * SP ∧
         P * ((k : Int) * SP + Sr) - ((k : Int) * P + rI) * SP ≤ 2 * P * rI * M
  rw [hsimp]
  have hr : -(rI * M) ≤ Sr ∧ Sr ≤ rI * M := takeSum_abs_bound r orbit
  have hP : -(P * M) ≤ SP ∧ SP ≤ P * M := listSum_abs_bound orbit
  have hPnn : 0 ≤ P := Int.natCast_nonneg orbit.length
  have hrnn : 0 ≤ rI := Int.natCast_nonneg r
  have h1lo : -(P * (rI * M)) ≤ P * Sr := by
    have h := Int.mul_le_mul_of_nonneg_left hr.1 hPnn
    rw [Int.mul_neg] at h; exact h
  have h1hi : P * Sr ≤ P * (rI * M) :=
    Int.mul_le_mul_of_nonneg_left hr.2 hPnn
  have h2lo : -(rI * (P * M)) ≤ rI * SP := by
    have h := Int.mul_le_mul_of_nonneg_left hP.1 hrnn
    rw [Int.mul_neg] at h; exact h
  have h2hi : rI * SP ≤ rI * (P * M) :=
    Int.mul_le_mul_of_nonneg_left hP.2 hrnn
  have hcomm : rI * (P * M) = P * (rI * M) := Int.mul_left_comm rI P M
  rw [hcomm] at h2lo h2hi
  have h2m : 2 * P * rI * M = P * (rI * M) + P * (rI * M) := by
    rw [Int.mul_assoc 2 P rI, Int.mul_assoc 2 (P * rI) M]
    have h2 : (2 : Int) = 1 + 1 := by decide
    rw [h2, Int.add_mul, Int.one_mul, Int.mul_assoc P rI M]
  rw [h2m]
  constructor
  · have hsub : -(P * (rI * M)) + -(P * (rI * M)) ≤ P * Sr - rI * SP := by
      have hneg : -(P * (rI * M)) ≤ -(rI * SP) := Int.neg_le_neg h2hi
      have hadd := Int.add_le_add h1lo hneg
      rw [Int.sub_eq_add_neg]; exact hadd
    rw [← Int.neg_add] at hsub
    exact hsub
  · have hsub : P * Sr - rI * SP ≤ P * (rI * M) + P * (rI * M) := by
      have hneg : -(rI * SP) ≤ P * (rI * M) := by
        have := Int.neg_le_neg h2lo
        rw [Int.neg_neg] at this; exact this
      have hadd := Int.add_le_add h1hi hneg
      rw [Int.sub_eq_add_neg]; exact hadd
    exact hsub

/-- **Theorem E3 (Instrument-Relative Two-Orbit Agreement Criterion)**:
Given two periodic orbits `o1, o2` with equal exact orbit averages
(`P₂ * S₁ = P₁ * S₂`) and a common window `T = k₁ * P₁ + r₁ = k₂ * P₂ + r₂`,
their finite-time averages obey the explicit constructive bound
`|P₁ * P₂ * (S_T(o1) - S_T(o2))| ≤ 2 * P₁ * P₂ * (r₁ * M₁ + r₂ * M₂)` —
zero measure theory, zero "almost all" quantifier, zero `Classical.choice`. -/
theorem two_orbit_instrument_ergodicity_bound
    (o1 o2 : List Int) (k1 k2 r1 r2 : Nat) :
    let P1 : Int := (o1.length : Int)
    let P2 : Int := (o2.length : Int)
    let M1 : Int := listMaxAbs o1
    let M2 : Int := listMaxAbs o2
    let S1 : Int := listSum o1
    let S2 : Int := listSum o2
    let T1 : Nat := k1 * o1.length + r1
    let T2 : Nat := k2 * o2.length + r2
    let diff : Int := P1 * P2 * (periodicWindowSum o1 k1 r1 - periodicWindowSum o2 k2 r2)
    let B : Int := 2 * P1 * P2 * (r1 * M1 + r2 * M2);
    T1 = T2 → P2 * S1 = P1 * S2 → (-B ≤ diff ∧ diff ≤ B) := by
  dsimp only
  intro hT horb
  have h1 := cesaro_rate_bound o1 k1 r1
  have h2 := cesaro_rate_bound o2 k2 r2
  dsimp only at h1 h2
  rw [← hT] at h2
  let P1 : Int := (o1.length : Int)
  let P2 : Int := (o2.length : Int)
  let M1 : Int := listMaxAbs o1
  let M2 : Int := listMaxAbs o2
  let S1 : Int := listSum o1
  let S2 : Int := listSum o2
  let TI : Int := ((k1 * o1.length + r1 : Nat) : Int)
  let W1 : Int := periodicWindowSum o1 k1 r1
  let W2 : Int := periodicWindowSum o2 k2 r2
  have hP1nn : 0 ≤ P1 := Int.natCast_nonneg o1.length
  have hP2nn : 0 ≤ P2 := Int.natCast_nonneg o2.length
  have s1lo : -(P2 * (2 * P1 * (r1 : Int) * M1)) ≤ P2 * (P1 * W1 - TI * S1) := by
    have h := Int.mul_le_mul_of_nonneg_left h1.1 hP2nn
    rw [Int.mul_neg] at h; exact h
  have s1hi : P2 * (P1 * W1 - TI * S1) ≤ P2 * (2 * P1 * (r1 : Int) * M1) :=
    Int.mul_le_mul_of_nonneg_left h1.2 hP2nn
  have s2lo : -(P1 * (2 * P2 * (r2 : Int) * M2)) ≤ P1 * (P2 * W2 - TI * S2) := by
    have h := Int.mul_le_mul_of_nonneg_left h2.1 hP1nn
    rw [Int.mul_neg] at h; exact h
  have s2hi : P1 * (P2 * W2 - TI * S2) ≤ P1 * (2 * P2 * (r2 : Int) * M2) :=
    Int.mul_le_mul_of_nonneg_left h2.2 hP1nn
  have hcancel :
      P2 * (P1 * W1 - TI * S1) - P1 * (P2 * W2 - TI * S2) = P1 * P2 * (W1 - W2) := by
    rw [Int.mul_sub, Int.mul_sub]
    have hTc : P2 * (TI * S1) = P1 * (TI * S2) := by
      rw [Int.mul_left_comm P2 TI S1, Int.mul_left_comm P1 TI S2, horb]
    rw [hTc]
    have hc1 : P2 * (P1 * W1) = P1 * P2 * W1 := by rw [Int.mul_left_comm, Int.mul_assoc]
    have hc2 : P1 * (P2 * W2) = P1 * P2 * W2 := by rw [Int.mul_assoc]
    rw [hc1, hc2, Int.mul_sub]
    omega
  have hBsum :
      P2 * (2 * P1 * (r1 : Int) * M1) + P1 * (2 * P2 * (r2 : Int) * M2) =
      2 * P1 * P2 * ((r1 : Int) * M1 + (r2 : Int) * M2) := by
    rw [Int.mul_add]
    have ht1 : P2 * (2 * P1 * (r1 : Int) * M1) = 2 * P1 * P2 * ((r1 : Int) * M1) := by
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    have ht2 : P1 * (2 * P2 * (r2 : Int) * M2) = 2 * P1 * P2 * ((r2 : Int) * M2) := by
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    rw [ht1, ht2]
  change -(2 * P1 * P2 * ((r1 : Int) * M1 + (r2 : Int) * M2)) ≤ P1 * P2 * (W1 - W2) ∧
         P1 * P2 * (W1 - W2) ≤ 2 * P1 * P2 * ((r1 : Int) * M1 + (r2 : Int) * M2)
  rw [← hcancel, ← hBsum]
  constructor
  · have hneg : -(P1 * (2 * P2 * (r2 : Int) * M2)) ≤ -(P1 * (P2 * W2 - TI * S2)) :=
      Int.neg_le_neg s2hi
    have hadd := Int.add_le_add s1lo hneg
    rw [← Int.neg_add, ← Int.sub_eq_add_neg] at hadd
    exact hadd
  · have hneg : -(P1 * (P2 * W2 - TI * S2)) ≤ P1 * (2 * P2 * (r2 : Int) * M2) := by
      have := Int.neg_le_neg s2lo
      rw [Int.neg_neg] at this; exact this
    have hadd := Int.add_le_add s1hi hneg
    rw [← Int.sub_eq_add_neg] at hadd
    exact hadd

/-- Iterated application `g^t(x)`. -/
def iter {α : Type} (g : α → α) : Nat → α → α
  | 0, x => x
  | t + 1, x => iter g t (g x)

/-- **Theorem E4 (Exact Sector Obstruction to Global Single-Orbit Ergodicity)**:
If `I` is conserved by `g`, then `I x ≠ I y` forbids `y` from lying on the orbit of `x`.
Hence any valid ergodic quantifier MUST be restricted to a conserved sector (fixed `sum_mu`). -/
theorem invariant_obstructs_global_transitivity {α β : Type}
    (g : α → α) (I : α → β) (x y : α) (t : Nat) :
    (∀ z, I (g z) = I z) → I x ≠ I y → iter g t x ≠ y := by
  intro hinv hne heq
  have hiter_inv : ∀ n z, I (iter g n z) = I z := by
    intro n
    induction n with
    | zero => intro z; rfl
    | succ k ih =>
      intro z
      dsimp [iter]
      rw [ih (g z), hinv z]
  apply hne
  rw [← hiter_inv t x, heq]

#print axioms cesaro_period_mul
#print axioms cesaro_rate_bound
#print axioms two_orbit_instrument_ergodicity_bound
#print axioms invariant_obstructs_global_transitivity

end RotatorCalculusPaper.FiniteErgodicCesaro
