/-
  MathlibBridge/StokesJordanLebesgueBridge.lean
  Contour 2 (`MathlibBridge`):
  Connects the constructive Contour 1 module `StokesJordanLebesgueMeasure`
  (`0 Mathlib`, `0 Classical.choice`, `0 sorryAx`) to classical `Mathlib` objects:
  1. `sumFin` coincides with `Finset.sum (Finset.range n)`.
  2. `riemannColumnSum` and `lebesgueLayerSum` agree with the Bochner integral
     over `Measure.count` on `Fin m × Fin n`.
  3. The graded dyadic contraction module `dyadicCoverSum K` realizes the exact
     real geometric partial sum `∑_{k<K} 1 / (N · 2^{k+1}) < 1 / N`, and every
     Calkin–Wilf rational node belongs to its real closed interval `I_k(N)`.
  4. Generalized Young–Legendre inequality for arbitrary non-negative rationals
     `a, b : ℚ` (with `integer_young_real_bridge` as a direct corollary).
  5. Continuous Lebesgue `volume` on `ℝ × ℝ` for arbitrary real/rational plaquettes
     and arbitrary monotone rational (e.g. Stern–Brocot) grids, matching the global
     discrete Green–Stokes boundary circulations (`α₁ = -y dx` and `α₂ = x dy`).
  6. Complex unit-circle bridge for the root-free Weierstrass stereographic lift
     for arbitrary `C, S : ℝ` (and `Int` as a corollary).
-/

import StokesJordanLebesgueMeasure
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic

set_option AxiomGuard.enforce false

namespace DqmMathlibBridge

open RotatorCalculusPaper MeasureTheory

/-- `sumFin n f` agrees with Mathlib's `∑ i ∈ Finset.range n, f i`. -/
theorem sumFin_eq_finset_sum (n : Nat) (f : Nat → Int) :
    sumFin n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero =>
    simp [sumFin]
  | succ n ih =>
    simp [sumFin, Finset.sum_range_succ, ih]

/-- Helper: integrability of a `Finset.sum` of integrable functions. -/
private theorem integrable_finset_sum_aux {X ι : Type*} [MeasurableSpace X]
    {μ : Measure X} (s : Finset ι) (f : ι → X → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-- Helper: linearity of the Bochner integral over a `Finset.sum`. -/
private theorem integral_finset_sum_aux {X ι : Type*} [MeasurableSpace X]
    {μ : Measure X} (s : Finset ι) (f : ι → X → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, (∑ i ∈ s, f i x) ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a t ha ih =>
    have hfa : Integrable (f a) μ := hf a (Finset.mem_insert_self a t)
    have hft : ∀ i ∈ t, Integrable (f i) μ := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    rw [integral_add hfa (integrable_finset_sum_aux t f hft), ih hft]

/-- Both `riemannColumnSum` and `lebesgueLayerSum` coincide with the classical Bochner integral
    over the counting measure on `Fin m × Fin n`. -/
theorem riemann_lebesgue_eq_bochner_count_integral
    (M : Nat → Nat → Int) (wx wy : Nat → Int) (m n : Nat) :
    let F : Fin m × Fin n → ℝ := fun p =>
      (wx p.1 : ℝ) * (M p.1 p.2 : ℝ) * (wy p.2 : ℝ)
    ((riemannColumnSum M wx wy m n : Int) : ℝ) = ∫ p, F p ∂Measure.count ∧
    ((lebesgueLayerSum M wx wy m n : Int) : ℝ) = ∫ p, F p ∂Measure.count := by
  intro F
  have hInt : ∫ p, F p ∂Measure.count =
      ∑ i : Fin m, ∑ j : Fin n, (wx i : ℝ) * (M i j : ℝ) * (wy j : ℝ) := by
    rw [integral_fintype (Integrable.of_finite)]
    simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul]
    rw [Fintype.sum_prod_type]
  have hR : ((riemannColumnSum M wx wy m n : Int) : ℝ) =
      ∑ i : Fin m, ∑ j : Fin n, (wx i : ℝ) * (M i j : ℝ) * (wy j : ℝ) := by
    unfold riemannColumnSum
    rw [sumFin_eq_finset_sum]
    push_cast
    rw [← Fin.sum_univ_eq_sum_range (fun i => (wx i : ℝ) * ((sumFin n (fun j => M i j * wy j) : Int) : ℝ)) m]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [sumFin_eq_finset_sum]
    push_cast
    rw [Finset.mul_sum]
    rw [← Fin.sum_univ_eq_sum_range (fun j => (wx i : ℝ) * ((M i j : ℝ) * (wy j : ℝ))) n]
    refine Finset.sum_congr rfl ?_
    intro j _
    ring
  have hFub := thm_fubini_riemann_lebesgue_duality M wx wy m n
  refine ⟨by rw [hR, hInt], ?_⟩
  rw [← hFub, hR, hInt]

/-- Exact real realization of the constructive graded measure-zero bound:
    `∑_{k<K} 1 / (N · 2^{k+1}) = dyadicCoverSum K / (N · 2^K) < 1 / N`. -/
theorem dyadicCoverSum_real_lt_inv (K N : Nat) (hN : 0 < N) :
    (∑ k ∈ Finset.range K, (1 : ℝ) / ((N : ℝ) * (2 : ℝ) ^ (k + 1))) =
      (dyadicCoverSum K : ℝ) / ((N : ℝ) * (2 : ℝ) ^ K) ∧
    (dyadicCoverSum K : ℝ) / ((N : ℝ) * (2 : ℝ) ^ K) < (1 : ℝ) / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hEq : (∑ k ∈ Finset.range K, (1 : ℝ) / ((N : ℝ) * (2 : ℝ) ^ (k + 1))) =
      (dyadicCoverSum K : ℝ) / ((N : ℝ) * (2 : ℝ) ^ K) := by
    induction K with
    | zero =>
      simp [dyadicCoverSum]
    | succ K ih =>
      rw [Finset.sum_range_succ, ih, dyadicCoverSum]
      have h2K : ((2 : ℝ) ^ K) ≠ 0 := pow_ne_zero K (by norm_num)
      have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
      push_cast
      field_simp [h2K, hNne]
      ring
  have hLt : (dyadicCoverSum K : ℝ) / ((N : ℝ) * (2 : ℝ) ^ K) < (1 : ℝ) / (N : ℝ) := by
    have hNat : N * dyadicCoverSum K < N * 2 ^ K :=
      (dyadic_cover_lt_inv K N hN).2
    have hReal : (N : ℝ) * (dyadicCoverSum K : ℝ) < (N : ℝ) * (2 : ℝ) ^ K := by
      exact_mod_cast hNat
    have hDenPos : (0 : ℝ) < (N : ℝ) * (2 : ℝ) ^ K :=
      mul_pos hNpos (pow_pos (by norm_num) K)
    rw [div_lt_div_iff₀ hDenPos hNpos]
    simpa [mul_comm] using hReal
  exact ⟨hEq, hLt⟩

/-- Every Calkin–Wilf rational node `p_k / q_k` lies inside its real closed covering interval
    `I_k(N) = [p_k / q_k - 1/(N · 2^{k+2}), p_k / q_k + 1/(N · 2^{k+2})]`. -/
theorem calkinWilf_real_mem_cover (N k : Nat) (hN : 0 < N) :
    let node := calkinWilf k
    let p : ℝ := node.1
    let q : ℝ := node.2
    let halfDen : ℝ := (N : ℝ) * (2 : ℝ) ^ (k + 2)
    (p / q) ∈ Set.Icc ((p * halfDen - q) / (q * halfDen)) ((p * halfDen + q) / (q * halfDen)) := by
  have hCW := thm_calkin_wilf_rationals_graded_measure_zero N 0 k hN
  dsimp only at hCW ⊢
  have hqPos : (0 : ℝ) < ((calkinWilf k).2 : ℝ) := Nat.cast_pos.mpr hCW.1.2.1
  have hdPos : (0 : ℝ) < (N : ℝ) * (2 : ℝ) ^ (k + 2) :=
    mul_pos (Nat.cast_pos.mpr hN) (pow_pos (by norm_num) (k + 2))
  have hqdPos : (0 : ℝ) < ((calkinWilf k).2 : ℝ) * ((N : ℝ) * (2 : ℝ) ^ (k + 2)) :=
    mul_pos hqPos hdPos
  rcases hCW.2.1 with ⟨hL, hR⟩
  constructor
  · rw [div_le_div_iff₀ hqdPos hqPos]
    exact_mod_cast hL
  · rw [div_le_div_iff₀ hqPos hqdPos]
    exact_mod_cast hR

/-- Generalized Young–Legendre inequality for arbitrary non-negative rationals `a, b : ℚ`
    and rational conjugate exponents `p = (m + k) / m`, `q = (m + k) / k` (`m + k > 0`),
    derived directly from the constructive integer theorem `thm_integer_young_inequality`. -/
theorem rational_young_real_bridge
    (m k : Nat) (hmk : 0 < m + k) (a b : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a : ℝ) ^ m * (b : ℝ) ^ k ≤
      ((m : ℝ) / ((m + k : Nat) : ℝ)) * (a : ℝ) ^ (m + k) +
      ((k : ℝ) / ((m + k : Nat) : ℝ)) * (b : ℝ) ^ (m + k) := by
  let d : Int := (a.den * b.den : Nat)
  have hdPos : (0 : Int) < d := by
    dsimp only [d]
    exact_mod_cast Nat.mul_pos a.den_pos b.den_pos
  let A : Int := a.num * (b.den : Int)
  let B : Int := b.num * (a.den : Int)
  have hA : 0 ≤ A := Int.mul_nonneg (Rat.num_nonneg.mpr ha) (Int.natCast_nonneg b.den)
  have hB : 0 ≤ B := Int.mul_nonneg (Rat.num_nonneg.mpr hb) (Int.natCast_nonneg a.den)
  have hInt := thm_integer_young_inequality m k A B hA hB
  have hReal : ((m + k : Nat) : ℝ) * ((A : ℝ) ^ m * (B : ℝ) ^ k) ≤
      (m : ℝ) * (A : ℝ) ^ (m + k) + (k : ℝ) * (B : ℝ) ^ (m + k) := by
    exact_mod_cast hInt
  have hdRPos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdPos
  have hPowPos : (0 : ℝ) < (d : ℝ) ^ (m + k) := pow_pos hdRPos (m + k)
  have hmkPos : (0 : ℝ) < ((m + k : Nat) : ℝ) := Nat.cast_pos.mpr hmk
  have haEq : (a : ℝ) = (A : ℝ) / (d : ℝ) := by
    dsimp only [A, d]
    rw [Rat.cast_def]
    push_cast
    have hbd : (b.den : ℝ) ≠ 0 := by exact_mod_cast b.den_pos.ne'
    have had : (a.den : ℝ) ≠ 0 := by exact_mod_cast a.den_pos.ne'
    field_simp [hbd, had]
  have hbEq : (b : ℝ) = (B : ℝ) / (d : ℝ) := by
    dsimp only [B, d]
    rw [Rat.cast_def]
    push_cast
    have hbd : (b.den : ℝ) ≠ 0 := by exact_mod_cast b.den_pos.ne'
    have had : (a.den : ℝ) ≠ 0 := by exact_mod_cast a.den_pos.ne'
    field_simp [hbd, had]
  rw [haEq, hbEq]
  have hDiv := div_le_div_of_nonneg_right hReal (le_of_lt (mul_pos hmkPos hPowPos))
  have hNeMk : ((m + k : Nat) : ℝ) ≠ 0 := ne_of_gt hmkPos
  have hNeD : (d : ℝ) ≠ 0 := ne_of_gt hdRPos
  have hL : ((A : ℝ) / (d : ℝ)) ^ m * ((B : ℝ) / (d : ℝ)) ^ k =
      (((m + k : Nat) : ℝ) * ((A : ℝ) ^ m * (B : ℝ) ^ k)) /
        (((m + k : Nat) : ℝ) * (d : ℝ) ^ (m + k)) := by
    rw [div_pow, div_pow, pow_add]
    field_simp [hNeMk, hNeD]
  have hR : ((m : ℝ) * (A : ℝ) ^ (m + k) + (k : ℝ) * (B : ℝ) ^ (m + k)) /
        (((m + k : Nat) : ℝ) * (d : ℝ) ^ (m + k)) =
      ((m : ℝ) / ((m + k : Nat) : ℝ)) * ((A : ℝ) / (d : ℝ)) ^ (m + k) +
      ((k : ℝ) / ((m + k : Nat) : ℝ)) * ((B : ℝ) / (d : ℝ)) ^ (m + k) := by
    rw [div_pow, div_pow]
    field_simp [hNeMk, hNeD]
  rw [hL, ← hR]
  exact hDiv

/-- Direct specialization of `rational_young_real_bridge` to natural numbers `a, b : Nat`. -/
theorem integer_young_real_bridge
    (m k : Nat) (hmk : 0 < m + k) (a b : Nat) :
    (a : ℝ) ^ m * (b : ℝ) ^ k ≤
      ((m : ℝ) / ((m + k : Nat) : ℝ)) * (a : ℝ) ^ (m + k) +
      ((k : ℝ) / ((m + k : Nat) : ℝ)) * (b : ℝ) ^ (m + k) := by
  simpa using rational_young_real_bridge m k hmk (a : ℚ) (b : ℚ)
    (Nat.cast_nonneg a) (Nat.cast_nonneg b)

/-- General real Lebesgue `volume` of a rectangle `Ico xL xR ×ˢ Ico yL yR` equals `(xR - xL)(yR - yL)`
    and agrees with both 1-form circulations `∮(-y dx)` and `∮(x dy)`. -/
theorem plaquette_volume_eq_real_area
    (xL xR yL yR : ℝ) (hx : xL ≤ xR) (hy : yL ≤ yR) :
    let P : Set (ℝ × ℝ) := Set.Ico xL xR ×ˢ Set.Ico yL yR
    (volume P).toReal = (xR - xL) * (yR - yL) ∧
    (volume P).toReal = -yL * (xR - xL) + yR * (xR - xL) ∧
    (volume P).toReal = xR * (yR - yL) - xL * (yR - yL) := by
  intro P
  have hxR : 0 ≤ xR - xL := sub_nonneg.mpr hx
  have hyR : 0 ≤ yR - yL := sub_nonneg.mpr hy
  have hVol : (volume P).toReal = (xR - xL) * (yR - yL) := by
    dsimp only [P]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal hxR, ENNReal.toReal_ofReal hyR]
  exact ⟨hVol, by rw [hVol]; ring, by rw [hVol]; ring⟩

/-- Integer-coordinate specialization matching Contour 1's `plaquetteArea` and 1-forms. -/
theorem plaquette_volume_eq_stokes_area
    (xL xR yL yR : Int) (hx : xL ≤ xR) (hy : yL ≤ yR) :
    let P : Set (ℝ × ℝ) := Set.Ico (xL : ℝ) (xR : ℝ) ×ˢ Set.Ico (yL : ℝ) (yR : ℝ)
    (volume P).toReal = ((plaquetteArea xL xR yL yR : Int) : ℝ) ∧
    (volume P).toReal = ((stokesForm1Circulation xL xR yL yR : Int) : ℝ) ∧
    (volume P).toReal = ((stokesForm2Circulation xL xR yL yR : Int) : ℝ) := by
  intro P
  have hR := (plaquette_volume_eq_real_area (xL : ℝ) (xR : ℝ) (yL : ℝ) (yR : ℝ)
    (by exact_mod_cast hx) (by exact_mod_cast hy)).1
  have hVol : (volume P).toReal = ((plaquetteArea xL xR yL yR : Int) : ℝ) := by
    rw [hR]
    unfold plaquetteArea
    push_cast
    rfl
  have hS := thm_stokes_gauge_coboundary_exact xL xR yL yR 0 0 0 0 0 0 []
  exact ⟨hVol, by rw [hVol, ← hS.1], by rw [hVol, ← hS.2.1]⟩

/-- Continuous Lebesgue–Bochner Green–Stokes duality on an arbitrary monotone **real**
    (and hence rational / Stern–Brocot) grid `xs, ys : Nat → ℝ` with real cell weights `M`. -/
theorem real_grid_green_stokes_eq_lebesgue_bochner_integral
    (M : Nat → Nat → ℝ) (xs ys : Nat → ℝ) (m n : Nat)
    (hxs : ∀ i, i < m → xs i ≤ xs (i + 1))
    (hys : ∀ j, j < n → ys j ≤ ys (j + 1)) :
    let P : Fin m → Fin n → Set (ℝ × ℝ) := fun i j =>
      Set.Ico (xs i) (xs (i + 1)) ×ˢ Set.Ico (ys j) (ys (j + 1))
    let f : ℝ × ℝ → ℝ := fun p =>
      ∑ i : Fin m, ∑ j : Fin n, Set.indicator (P i j) (fun _ => M i j) p
    let bdryAlpha1 : ℝ :=
      ∑ i : Fin m, (xs (i + 1) - xs i) *
        ((∑ j : Fin n, (M i j - (if (j : Nat) = 0 then 0 else M i (j - 1))) * (-ys j)) +
         (if n = 0 then 0 else M i (n - 1) * ys n))
    let bdryAlpha2 : ℝ :=
      ∑ j : Fin n, (ys (j + 1) - ys j) *
        ((∑ i : Fin m, ((if (i : Nat) = 0 then 0 else M (i - 1) j) - M i j) * xs i) +
         (if m = 0 then 0 else M (m - 1) j * xs m))
    (∫ p : ℝ × ℝ, f p ∂volume) = bdryAlpha1 ∧
    (∫ p : ℝ × ℝ, f p ∂volume) = bdryAlpha2 := by
  dsimp only
  let P : Fin m → Fin n → Set (ℝ × ℝ) := fun i j =>
    Set.Ico (xs i) (xs (i + 1)) ×ˢ Set.Ico (ys j) (ys (j + 1))
  have hMeas : ∀ (i : Fin m) (j : Fin n), MeasurableSet (P i j) :=
    fun _ _ => measurableSet_Ico.prod measurableSet_Ico
  have hFin : ∀ (i : Fin m) (j : Fin n), volume (P i j) < ⊤ := by
    intro i j
    dsimp only [P]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hIntIJ : ∀ (i : Fin m) (j : Fin n),
      Integrable (Set.indicator (P i j) (fun _ => M i j)) volume :=
    fun i j => (integrable_indicator_iff (hMeas i j)).2 (integrableOn_const (hs := (hFin i j).ne))
  have hTerm : ∀ (i : Fin m) (j : Fin n),
      (∫ p : ℝ × ℝ, Set.indicator (P i j) (fun _ => M i j) p ∂volume) =
      (xs (i + 1) - xs i) * (M i j * (ys (j + 1) - ys j)) := by
    intro i j
    rw [integral_indicator_const (M i j) (hMeas i j)]
    simp only [Measure.real, smul_eq_mul]
    rw [(plaquette_volume_eq_real_area (xs i) (xs (i + 1)) (ys j) (ys (j + 1))
      (hxs i i.isLt) (hys j j.isLt)).1]
    ring
  have hIntSum : (∫ p : ℝ × ℝ,
      (∑ i : Fin m, ∑ j : Fin n, Set.indicator (P i j) (fun _ => M i j) p) ∂volume) =
      ∑ i : Fin m, ∑ j : Fin n, (xs (i + 1) - xs i) * (M i j * (ys (j + 1) - ys j)) := by
    rw [integral_finset_sum_aux Finset.univ _ (fun i _ => by
      clear hTerm
      induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
      | empty => simp
      | insert j u hj ih =>
        simp only [Finset.sum_insert hj]
        exact (hIntIJ i j).add ih)]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [integral_finset_sum_aux Finset.univ _ (fun j _ => hIntIJ i j)]
    exact Finset.sum_congr rfl (fun j _ => hTerm i j)
  have hAbel : ∀ (k : Nat) (g y : Nat → ℝ),
      (∑ j : Fin k, g j * (y (j + 1) - y j)) =
      (if k = 0 then 0 else g (k - 1) * y k) -
      ∑ j : Fin k, (g j - (if (j : Nat) = 0 then 0 else g (j - 1))) * y j := by
    intro k g y
    induction k with
    | zero =>
      simp
    | succ k ih =>
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      dsimp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      cases k with
      | zero =>
        simp
        ring
      | succ k' =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        ring
  have h1 : (∑ i : Fin m, ∑ j : Fin n, (xs (i + 1) - xs i) * (M i j * (ys (j + 1) - ys j))) =
      ∑ i : Fin m, (xs (i + 1) - xs i) *
        ((∑ j : Fin n, (M i j - (if (j : Nat) = 0 then 0 else M i (j - 1))) * (-ys j)) +
         (if n = 0 then 0 else M i (n - 1) * ys n)) := by
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [← Finset.mul_sum, hAbel n (fun j => M i j) ys]
    congr 1
    have hNeg : (∑ j : Fin n, (M i j - (if (j : Nat) = 0 then 0 else M i (j - 1))) * (-ys j)) =
        -(∑ j : Fin n, (M i j - (if (j : Nat) = 0 then 0 else M i (j - 1))) * ys j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl ?_
      intro j _
      ring
    rw [hNeg]
    ring
  have h2 : (∑ i : Fin m, ∑ j : Fin n, (xs (i + 1) - xs i) * (M i j * (ys (j + 1) - ys j))) =
      ∑ j : Fin n, (ys (j + 1) - ys j) *
        ((∑ i : Fin m, ((if (i : Nat) = 0 then 0 else M (i - 1) j) - M i j) * xs i) +
         (if m = 0 then 0 else M (m - 1) j * xs m)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro j _
    have hRe : (∑ i : Fin m, (xs (i + 1) - xs i) * (M i j * (ys (j + 1) - ys j))) =
        (ys (j + 1) - ys j) * ∑ i : Fin m, M i j * (xs (i + 1) - xs i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      ring
    rw [hRe, hAbel m (fun i => M i j) xs]
    congr 1
    have hNeg : (∑ i : Fin m, ((if (i : Nat) = 0 then 0 else M (i - 1) j) - M i j) * xs i) =
        -(∑ i : Fin m, (M i j - (if (i : Nat) = 0 then 0 else M (i - 1) j)) * xs i) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl ?_
      intro i _
      ring
    rw [hNeg]
    ring
  exact ⟨by rw [hIntSum, h1], by rw [hIntSum, h2]⟩

/-- Rational-grid specialization (`xs, ys : Nat → ℚ`), directly covering arbitrary Stern–Brocot
    rational grids on `ℝ × ℝ`. -/
theorem rational_grid_green_stokes_eq_lebesgue_bochner_integral
    (M : Nat → Nat → ℚ) (xs ys : Nat → ℚ) (m n : Nat)
    (hxs : ∀ i, i < m → xs i ≤ xs (i + 1))
    (hys : ∀ j, j < n → ys j ≤ ys (j + 1)) :
    let P : Fin m → Fin n → Set (ℝ × ℝ) := fun i j =>
      Set.Ico (xs i : ℝ) (xs (i + 1) : ℝ) ×ˢ Set.Ico (ys j : ℝ) (ys (j + 1) : ℝ)
    let f : ℝ × ℝ → ℝ := fun p =>
      ∑ i : Fin m, ∑ j : Fin n, Set.indicator (P i j) (fun _ => (M i j : ℝ)) p
    let bdryAlpha1 : ℝ :=
      ∑ i : Fin m, ((xs (i + 1) : ℝ) - (xs i : ℝ)) *
        ((∑ j : Fin n, ((M i j : ℝ) - (if (j : Nat) = 0 then 0 else (M i (j - 1) : ℝ))) * (-(ys j : ℝ))) +
         (if n = 0 then 0 else (M i (n - 1) : ℝ) * (ys n : ℝ)))
    let bdryAlpha2 : ℝ :=
      ∑ j : Fin n, ((ys (j + 1) : ℝ) - (ys j : ℝ)) *
        ((∑ i : Fin m, ((if (i : Nat) = 0 then 0 else (M (i - 1) j : ℝ)) - (M i j : ℝ)) * (xs i : ℝ)) +
         (if m = 0 then 0 else (M (m - 1) j : ℝ) * (xs m : ℝ)))
    (∫ p : ℝ × ℝ, f p ∂volume) = bdryAlpha1 ∧
    (∫ p : ℝ × ℝ, f p ∂volume) = bdryAlpha2 :=
  real_grid_green_stokes_eq_lebesgue_bochner_integral
    (fun i j => (M i j : ℝ)) (fun i => (xs i : ℝ)) (fun j => (ys j : ℝ)) m n
    (fun i hi => by exact_mod_cast hxs i hi)
    (fun j hj => by exact_mod_cast hys j hj)

/-- General real complex unit-circle bridge for the Weierstrass stereographic lift:
    `(C, S) ↦ (C² - S², 2CS) / (C² + S²)` lands identically on `S¹ ⊂ ℂ` for any `C, S : ℝ`
    with `C² + S² > 0`. -/
theorem weierstrass_lift_unit_circle_complex_real
    (C S : ℝ) (hR : 0 < C * C + S * S) :
    let R : ℝ := C * C + S * S
    let z : ℂ := ⟨(C * C - S * S) / R, (2 * C * S) / R⟩
    Complex.normSq z = 1 := by
  intro R z
  have hRne : R ≠ 0 := ne_of_gt hR
  dsimp only [z]
  rw [Complex.normSq_mk]
  field_simp [hRne]
  dsimp only [R]
  ring

/-- Integer specialization anchored directly to Contour 1's `ModelTheoreticLimit.thm41`. -/
theorem weierstrass_lift_unit_circle_complex
    (C S : Int) (hR : 0 < C * C + S * S) :
    let R : Int := C * C + S * S
    let z : ℂ := ⟨((C * C - S * S : Int) : ℝ) / (R : ℝ), ((2 * C * S : Int) : ℝ) / (R : ℝ)⟩
    Complex.normSq z = 1 := by
  intro R z
  have _hId := (thm41_constructive_projective_real_intervals_stern_brocot_and_s1_isomorphism
    0 0 0 0 0 0 1 0 0 1 C S).2.2.2.1
  have hGen := weierstrass_lift_unit_circle_complex_real (C : ℝ) (S : ℝ) (by
    have : (0 : ℝ) < ((C * C + S * S : Int) : ℝ) := by exact_mod_cast hR
    push_cast at this
    exact this)
  dsimp only [R, z] at hGen ⊢
  push_cast
  exact hGen

end DqmMathlibBridge
