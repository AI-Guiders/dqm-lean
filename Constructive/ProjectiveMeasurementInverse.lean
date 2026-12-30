import ProjectiveFieldCalculus

/-!
  ProjectiveMeasurementInverse.lean — General Projective Theory of Contracting Operators
  =======================================================================================
  Contour 1A (Pure Constructive Mathematics):
  0 external dependencies (no Mathlib), 0 Classical.choice, 0 sorryAx.

  Generalizes the spectral & inverse decomposition of a discrete measurement operator
  from any specific lattice (e.g. O_2(3) in Contour 1B `MtCarrier`) to an arbitrary
  non-negative contracting projective pair `[w : d] ∈ ℙ¹(ℤ)` with `0 ≤ w ≤ d` and `0 < d`:

    * Projective involution `projInv [w : d] = [d : w]`: handles `ker (w = 0)` as the
      legal point at infinity `[1 : 0]`.
    * Semigroup nesting `[w^(N+M) : d^(N+M)] = [w^N * w^M : d^N * d^M]`.
    * Kernel invariance `w^N = 0 ↔ w = 0` for all `N ≥ 1`.
    * Two-limit Hadamard discontinuity of Tikhonov regularization at `(w, λ_n) = (0, 0)`.
    * Exact Tikhonov partition of unity and uniform AM-GM stability `4AB ≤ (A+B)^2`.
    * Projective Wronskian H-theorem in aperture `N` (reusing `fieldWronskian` from
      `ProjectiveFieldCalculus`):
        `-W(L, D)(N) = λ_n λ_d d^(2N) w^(2N) (d^2 - w^2) ≥ 0`,
      with exact fixed points `w = 0` (blind spot) and `w = d` (conserved invariant),
      and strict increase for every intermediate mode `0 < w < d`.
    * Relative deconvolution ladder: `d^M < d^(N+M)` for `N ≥ 1` and `1 < d`.
-/

namespace RotatorCalculusPaper.ProjectiveMeasurementInverse

/-! ## 1. Homogeneous Pairs on `ℙ¹(ℤ)` and Coordinate-Swap Involution -/

/-- Projective equality on homogeneous pairs `[a : b] = [c : d] ⇔ a * d = c * b`. -/
def projEq (a b c d : Int) : Prop :=
  a * d = c * b

/-- Coordinate-swap involution `ι([w : d]) = [d : w]` (formal projective inverse). -/
def projInv (p : Int × Int) : Int × Int :=
  (p.2, p.1)

/-- `projInv` is an involution: `ι(ι(p)) = p`. -/
theorem projInv_involutive (p : Int × Int) :
    projInv (projInv p) = p := by
  cases p; rfl

/-- Helper: `s * s ≥ 0` for all `s : Int` (pure core, 0 `Classical.choice`). -/
theorem sq_nonneg (s : Int) : 0 ≤ s * s := by
  if h : 0 ≤ s then
    exact Int.mul_nonneg h h
  else
    have hneg : 0 ≤ -s := by omega
    have hmul : 0 ≤ (-s) * (-s) := Int.mul_nonneg hneg hneg
    rw [Int.neg_mul_neg] at hmul
    exact hmul

/-- Helper: `a^n > 0` for `a > 0`. -/
theorem int_pow_pos {a : Int} (ha : 0 < a) (n : Nat) : 0 < a ^ n := by
  induction n with
  | zero => rw [Int.pow_zero]; decide
  | succ k ih => rw [Int.pow_succ]; exact Int.mul_pos ih ha

/-- Helper: `a^n = 0 ↔ a = 0` for `n ≥ 1`. -/
theorem int_pow_eq_zero_iff (a : Int) (n : Nat) (hn : 1 ≤ n) :
    a ^ n = 0 ↔ a = 0 := by
  constructor
  · intro h
    induction n with
    | zero => omega
    | succ k ih =>
      rw [Int.pow_succ] at h
      rcases Int.mul_eq_zero.mp h with h1 | h2
      · by_cases hk : k = 0
        · subst hk; rw [Int.pow_zero] at h1; omega
        · exact ih (by omega) h1
      · exact h2
  · intro ha
    subst ha
    cases n with
    | zero => omega
    | succ k => rw [Int.pow_succ, Int.mul_zero]

/-! ## 2. General Contracting Semigroup `[w^N : d^N]` -/

/-- **Theorem P1 (Contraction Preserved for All Apertures `N`)**:
For any `0 ≤ w ≤ d`, we have `0 ≤ w^N ≤ d^N`. -/
theorem projPow_contraction (N : Nat) (w d : Int) (hw : 0 ≤ w) (hwd : w ≤ d) :
    0 ≤ w ^ N ∧ w ^ N ≤ d ^ N := by
  induction N with
  | zero => rw [Int.pow_zero, Int.pow_zero]; exact ⟨by decide, by decide⟩
  | succ k ih =>
    rw [Int.pow_succ, Int.pow_succ]
    have hdk : 0 ≤ d ^ k := Int.le_trans ih.1 ih.2
    constructor
    · exact Int.mul_nonneg ih.1 hw
    · have h1 : w ^ k * w ≤ d ^ k * w := Int.mul_le_mul_of_nonneg_right ih.2 hw
      have h2 : d ^ k * w ≤ d ^ k * d := Int.mul_le_mul_of_nonneg_left hwd hdk
      exact Int.le_trans h1 h2

/-- **Theorem P2 (Exact Semigroup Nesting Law `[w^(N+M) : d^(N+M)]`)**. -/
theorem projPow_semigroup (N M : Nat) (w d : Int) :
    w ^ (N + M) = w ^ N * w ^ M ∧ d ^ (N + M) = d ^ N * d ^ M := by
  constructor <;> rw [Int.pow_add]

/-- **Theorem P3 (Kernel Invariance for Any Contracting Operator)**:
For all `N ≥ 1`, `w^N = 0 ↔ w = 0`. In `ℙ¹(ℤ)`, `projInv (w^N, d^N) = (d^N, 0) ~ [1 : 0]`. -/
theorem projPow_kernel_invariance (N : Nat) (hN : 1 ≤ N) (w d : Int) :
    (w ^ N = 0 ↔ w = 0) ∧
    (w = 0 → projEq (projInv (w ^ N, d ^ N)).1 (projInv (w ^ N, d ^ N)).2 1 0) := by
  refine ⟨int_pow_eq_zero_iff w N hN, ?_⟩
  intro hw
  subst hw
  unfold projInv projEq
  rw [(int_pow_eq_zero_iff 0 N hN).mpr rfl]
  simp

/-- **Theorem P4 (Relative Deconvolution Ladder)**:
For any `1 < d` and `N ≥ 1`, inverting only `M` steps has strictly smaller denominator
factor than inverting all `N + M` steps: `d^M < d^(N + M)`. -/
theorem proj_relative_ladder (N M : Nat) (hN : 1 ≤ N) (d : Int) (hd : 1 < d) :
    d ^ M < d ^ (N + M) := by
  have h1d : 1 < d ^ N := by
    induction N with
    | zero => omega
    | succ k ih =>
      rw [Int.pow_succ]
      by_cases hk : k = 0
      · subst hk; rw [Int.pow_zero, Int.one_mul]; exact hd
      · have h := ih (by omega)
        have hpos : 0 < d ^ k := by omega
        have hm : d ^ k * 1 < d ^ k * d := Int.mul_lt_mul_of_pos_left hd hpos
        omega
  have hdM : 0 < d ^ M := int_pow_pos (by omega) M
  rw [Int.pow_add]
  have hlt : 1 * d ^ M < d ^ N * d ^ M := Int.mul_lt_mul_of_pos_right h1d hdM
  simpa using hlt

/-! ## 3. Homogeneous Tikhonov Regularization & Pole Resolution Discontinuity -/

/-- Numerator of the Tikhonov inverse `R_{λ,N}` for eigenvalue `W/D` and `λ = λ_n/λ_d`. -/
def projTikhonovNum (W D lamD : Int) : Int :=
  lamD * D * W

/-- Shared denominator of Tikhonov inverse, resolved share, and loss projector. -/
def projTikhonovDen (W D lamN lamD : Int) : Int :=
  lamD * (W * W) + lamN * (D * D)

/-- Numerator of the resolved (visible) share `R * (W/D)`. -/
def projResolvedNum (W lamD : Int) : Int :=
  lamD * (W * W)

/-- Numerator of the loss projector `Π_{λ,N} = I - R_{λ,N} * (W/D)`. -/
def projLossNum (D lamN : Int) : Int :=
  lamN * (D * D)

/-- **Theorem P5 (Projective Hadamard Discontinuity at `(W, λ_n) = (0, 0)`)**:
- Along `λ_n = 0`: `R` is projectively equivalent to `projInv (W, D) = [D : W]`, which
  becomes the pole `[1 : 0]` at `W = 0`.
- Along `W = 0`: `R` is projectively equivalent to `[0 : 1]` for every `λ_n > 0`. -/
theorem projTikhonov_pole_resolution_discontinuity (W D lamN lamD : Int) :
    projEq (projTikhonovNum W D lamD) (projTikhonovDen W D 0 lamD) D W ∧
    projEq (projTikhonovNum 0 D lamD) (projTikhonovDen 0 D lamN lamD) 0 1 := by
  constructor
  · unfold projEq projTikhonovNum projTikhonovDen
    simp [Int.mul_comm, Int.mul_left_comm]
  · unfold projEq projTikhonovNum projTikhonovDen
    simp

/-- **Theorem P6 (Exact Partition of Unity & Uniform AM-GM Stability)**:
For all `W, D, λ_n, λ_d`:
- `resolved + loss = den`;
- `4 * (λ_d W²) * (λ_n D²) ≤ den²` (uniform bound without blow-up). -/
theorem projTikhonov_partition_and_amgm (W D lamN lamD : Int) :
    projResolvedNum W lamD + projLossNum D lamN = projTikhonovDen W D lamN lamD ∧
    4 * (lamD * (W * W)) * (lamN * (D * D)) ≤
    projTikhonovDen W D lamN lamD * projTikhonovDen W D lamN lamD := by
  constructor
  · unfold projResolvedNum projLossNum projTikhonovDen; rfl
  · unfold projTikhonovDen
    let A : Int := lamD * (W * W)
    let B : Int := lamN * (D * D)
    change 4 * A * B ≤ (A + B) * (A + B)
    have hsq : 0 ≤ (A - B) * (A - B) := sq_nonneg (A - B)
    have hid : (A + B) * (A + B) - 4 * A * B = (A - B) * (A - B) := by
      simp [Int.mul_add, Int.add_mul, Int.sub_mul, Int.mul_sub]
      have hcomm : A * B = B * A := Int.mul_comm A B
      rw [hcomm, Int.mul_assoc 4 A B, hcomm]
      omega
    omega

/-! ## 4. Projective Wronskian H-Theorem Along Aperture `N` -/

/-- Loss numerator as a function of aperture `N : Int` (clamped via `Int.toNat`). -/
def lossSeq (_w d lamN : Int) (N : Int) : Int :=
  projLossNum (d ^ N.toNat) lamN

/-- Shared Tikhonov denominator as a function of aperture `N : Int`. -/
def denSeq (w d lamN lamD : Int) (N : Int) : Int :=
  projTikhonovDen (w ^ N.toNat) (d ^ N.toNat) lamN lamD

/-- **Theorem P7 (Exact Projective Wronskian Identity for the Loss Projector `Π_{λ,N}`)**:
Reusing `fieldWronskian` from `ProjectiveFieldCalculus.lean`, for every aperture `n : Nat`:
  `-W(lossSeq, denSeq)(n) = λ_n * λ_d * (d^n)² * (w^n)² * (d² - w²)`. -/
theorem projLoss_wronskian_exact (w d lamN lamD : Int) (n : Nat) :
    -fieldWronskian (lossSeq w d lamN) (denSeq w d lamN lamD) (n : Int) =
    lamN * lamD * ((d ^ n) * (d ^ n)) * ((w ^ n) * (w ^ n)) * (d * d - w * w) := by
  unfold fieldWronskian fieldDeriv lossSeq denSeq projLossNum projTikhonovDen
  have hn1 : ((n : Int) + 1).toNat = n + 1 := by omega
  have hn0 : (n : Int).toNat = n := by omega
  rw [hn1, hn0, Int.pow_succ, Int.pow_succ]
  let W : Int := w ^ n
  let D : Int := d ^ n
  change -(lamN * (D * D) *
           ((lamD * (W * w * (W * w)) + lamN * (D * d * (D * d))) -
            (lamD * (W * W) + lamN * (D * D))) -
           (lamD * (W * W) + lamN * (D * D)) *
           (lamN * (D * d * (D * d)) - lamN * (D * D))) =
         lamN * lamD * (D * D) * (W * W) * (d * d - w * w)
  -- Algebraically expand both sides to verify exact cancellation of `lamN^2 * D^4 * d^2`.
  have h1 : lamN * (D * d * (D * d)) = lamN * (D * D) * (d * d) := by
    simp [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  have h2 : lamD * (W * w * (W * w)) = lamD * (W * W) * (w * w) := by
    simp [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  rw [h1, h2]
  let A : Int := lamD * (W * W)
  let B : Int := lamN * (D * D)
  change -(B * ((A * (w * w) + B * (d * d)) - (A + B)) -
           (A + B) * (B * (d * d) - B)) =
         lamN * lamD * (D * D) * (W * W) * (d * d - w * w)
  have hL :
      -(B * ((A * (w * w) + B * (d * d)) - (A + B)) -
        (A + B) * (B * (d * d) - B)) =
      A * B * (d * d - w * w) := by
    simp only [Int.mul_sub, Int.mul_add,
               Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    omega
  rw [hL]
  change (lamD * (W * W)) * (lamN * (D * D)) * (d * d - w * w) =
         lamN * lamD * (D * D) * (W * W) * (d * d - w * w)
  simp [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

/-- **Theorem P8 (Projective Wronskian H-Theorem & Fixed Points)**:
For any contracting mode `0 ≤ w ≤ d` (`0 < d`) and regularization `0 < λ_n, 0 < λ_d`:
1. `-W(lossSeq, denSeq)(n) ≥ 0` (loss never decreases with aperture `N`).
2. Strictly interior modes (`0 < w < d`): `-W > 0` strictly at every step `n → n + 1`.
3. Fixed points (`n ≥ 1`): `-W = 0` on both boundaries `w = 0` (blind-spot kernel,
   already annihilated after the first step) and `w = d` (conserved invariant for all `n`). -/
theorem projLoss_wronskian_h_theorem (w d lamN lamD : Int) (n : Nat)
    (hw : 0 ≤ w) (hwd : w ≤ d) (hd : 0 < d) (hlamN : 0 < lamN) (hlamD : 0 < lamD) :
    0 ≤ -fieldWronskian (lossSeq w d lamN) (denSeq w d lamN lamD) (n : Int) ∧
    (0 < w → w < d →
      0 < -fieldWronskian (lossSeq w d lamN) (denSeq w d lamN lamD) (n : Int)) ∧
    ((1 ≤ n ∧ w = 0) ∨ w = d →
      -fieldWronskian (lossSeq w d lamN) (denSeq w d lamN lamD) (n : Int) = 0) := by
  rw [projLoss_wronskian_exact]
  have hd2_diff : 0 ≤ d * d - w * w := by
    have h1 : w * w ≤ d * w := Int.mul_le_mul_of_nonneg_right hwd hw
    have h2 : d * w ≤ d * d := Int.mul_le_mul_of_nonneg_left hwd (by omega)
    omega
  have hdn : 0 < d ^ n := int_pow_pos hd n
  have hdn2 : 0 < (d ^ n) * (d ^ n) := Int.mul_pos hdn hdn
  have hwn2 : 0 ≤ (w ^ n) * (w ^ n) := sq_nonneg (w ^ n)
  have hlam : 0 < lamN * lamD := Int.mul_pos hlamN hlamD
  have hpref : 0 < lamN * lamD * ((d ^ n) * (d ^ n)) := Int.mul_pos hlam hdn2
  refine ⟨?_, ?_, ?_⟩
  · exact Int.mul_nonneg (Int.mul_nonneg (by omega) hwn2) hd2_diff
  · intro hwpos hwlt
    have hwn : 0 < w ^ n := int_pow_pos hwpos n
    have hwn2p : 0 < (w ^ n) * (w ^ n) := Int.mul_pos hwn hwn
    have h1 : w * w < d * w := Int.mul_lt_mul_of_pos_right hwlt hwpos
    have h2 : d * w < d * d := Int.mul_lt_mul_of_pos_left hwlt hd
    have hdiff_pos : 0 < d * d - w * w := by omega
    exact Int.mul_pos (Int.mul_pos hpref hwn2p) hdiff_pos
  · intro hfix
    rcases hfix with ⟨hn1, hw0⟩ | hwd_eq
    · subst hw0
      rw [(int_pow_eq_zero_iff 0 n hn1).mpr rfl]
      simp
    · subst hwd_eq
      simp

#print axioms projInv_involutive
#print axioms projPow_contraction
#print axioms projPow_semigroup
#print axioms projPow_kernel_invariance
#print axioms proj_relative_ladder
#print axioms projTikhonov_pole_resolution_discontinuity
#print axioms projTikhonov_partition_and_amgm
#print axioms projLoss_wronskian_exact
#print axioms projLoss_wronskian_h_theorem
end RotatorCalculusPaper.ProjectiveMeasurementInverse
