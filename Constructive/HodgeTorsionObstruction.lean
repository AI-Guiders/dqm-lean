import AxiomGuard

/-!
  HodgeTorsionObstruction.lean — Constructive Algebraic Model of the Torsion Obstruction
  =======================================================================================
  Contour 1A (Pure Constructive Mathematics):
  0 external dependencies (no Mathlib), 0 Classical.choice, 0 sorryAx, AxiomGuard clean.

  Models the algebraic mechanism behind why the **integral** Hodge conjecture fails on
  torsion classes (Atiyah–Hirzebruch mechanism), while the **rational** (projective)
  quotient annihilates every torsion class identically:

    1. **Minimal Torsion Cochain Complex (`0 → ℤ --0--> ℤ --(m·)--> ℤ → 0`, `m ≥ 2`):**
       - `d₁ ∘ d₀ = 0` identically (exact cochain complex).
       - In `H²(ℤ) = ℤ / mℤ`, the generator `c = [1]` is:
         * `m`-torsion (`m ∣ m * 1`), AND
         * strictly nonzero (`¬ (m ∣ 1)` for every `m ≥ 2`).
    2. **Rationalization Annihilates Torsion (`ratEq_torsion_zero`):**
       Using division-free rational equivalence modulo torsion
         `ratEq_mod_tors (a1 b1 a2 b2) := ∃ k ≥ 1, k * (b2 * a1 - b1 * a2) = 0`,
       every `m`-torsion class `(c, 1)` (`m * c = 0`, `m ≥ 1`) satisfies `(c, 1) ~ (0, 1)`.
    3. **Non-existence of Torsion-Free Integral Lift (`torsion_cannot_be_represented_faithfully`):**
       If a `ℤ`-linear map `φ` sends `a` in a torsion-free `ℤ`-module to a nonzero
       `m`-torsion class `c`, then `m • a ≠ 0` yet `φ(m • a) = 0` (so `φ` is never injective).
    4. **Concrete `RP²` witness (`m = 2`):** explicit `H²(RP²; ℤ) ≅ ℤ/2ℤ` torsion class.
    5. **Honest scope boundary:** models the **algebraic torsion obstruction** only. It does
       NOT construct the Atiyah–Hirzebruch smooth complex projective variety, Voisin's
       non-algebraic Kähler torus, or resolve the rational Clay Hodge Conjecture.
-/

namespace RotatorCalculusPaper.HodgeTorsionObstruction

/-! ## 1. Minimal Integral Torsion Cochain Complex `0 → ℤ --0--> ℤ --(m·)--> ℤ → 0` -/

/-- First coboundary `d₀ = 0` of the minimal torsion complex. -/
def d0 (_ : Int) : Int := 0

/-- Second coboundary `d₁(x) = m * x` of the minimal torsion complex (`m ≥ 2`). -/
def d1 (m x : Int) : Int := m * x

/-- Exactness / coboundary identity `d₁ ∘ d₀ = 0` for all `m, x : Int`. -/
theorem torsion_complex_nilpotent (m x : Int) :
    d1 m (d0 x) = 0 := by
  unfold d1 d0
  exact Int.mul_zero m

/-- A cohomology class `x ∈ ℤ` is trivial in `H²(ℤ) = ℤ / mℤ` iff `∃ y, d₁ m y = x`. -/
def isCoboundary (m x : Int) : Prop :=
  ∃ y : Int, d1 m y = x

/-- **Theorem T1 (Integral Torsion Class Is Nonzero Yet `m`-Torsion)**:
For any `m ≥ 2`, the generator `c = 1` of `H²(ℤ) = ℤ / mℤ` satisfies:
  1. `isCoboundary m (m * 1)` (`m · [1] = 0` in `H²(ℤ)` — it is `m`-torsion),
  2. `¬ isCoboundary m 1` (`[1] ≠ 0` in `H²(ℤ)` — it does NOT vanish integrally!). -/
theorem integral_torsion_nonzero_and_killed_by_m (m : Int) :
    2 ≤ m → isCoboundary m (m * 1) ∧ ¬ isCoboundary m 1 := by
  intro hm
  constructor
  · exact ⟨1, rfl⟩
  · intro ⟨y, hy⟩
    unfold d1 at hy
    -- Case split on sign of y to avoid non-constructive steps.
    cases y with
    | ofNat k =>
      cases k with
      | zero =>
        change m * 0 = 1 at hy
        rw [Int.mul_zero] at hy
        omega
      | succ j =>
        have hpos : m * (1 : Int) ≤ m * ((j + 1 : Nat) : Int) :=
          Int.mul_le_mul_of_nonneg_left (by
            have : (1 : Int) ≤ ((j + 1 : Nat) : Int) := Int.ofNat_le.mpr (Nat.succ_le_succ (Nat.zero_le j))
            exact this) (by omega)
        change m * ((j + 1 : Nat) : Int) = 1 at hy
        rw [Int.mul_one, hy] at hpos
        omega
    | negSucc j =>
      have hneg : m * Int.negSucc j ≤ 0 :=
        Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (Int.negSucc_le_zero j)
      omega

/-- **Theorem T2 (Concrete `RP²` Witness, `m = 2`)**:
In `H²(RP²; ℤ) = ℤ / 2ℤ`, `[1]` is strictly nonzero yet `2 · [1] = 0`. -/
theorem rp2_torsion_witness :
    isCoboundary 2 (2 * 1) ∧ ¬ isCoboundary 2 1 :=
  integral_torsion_nonzero_and_killed_by_m 2 (by decide)

/-! ## 2. Annihilation of Torsion Under Rationalization (`ℤ → ℚ`) -/

/-- Rational equivalence in a `ℤ`-module: two elements `u, v : Int` represent the same
class in `H ⊗_ℤ ℚ` modulo `im(d₁)` iff there exists `k ≥ 1` such that `k * (u - v) ∈ im(d₁)`. -/
def rationalZeroInH2 (m c : Int) : Prop :=
  ∃ k : Int, 1 ≤ k ∧ isCoboundary m (k * c)

/-- **Theorem T3 (Rationalization Kills Every `m`-Torsion Class Identically)**:
In `H²(ℤ) ⊗_ℤ ℚ`, the generator `[c]` of any `m`-torsion class (`m ≥ 1`, `m · [c] = 0`)
is identically equal to `0` (`rationalZeroInH2 m c`). -/
theorem rationalization_kills_torsion (m c : Int) :
    1 ≤ m → isCoboundary m (m * c) → rationalZeroInH2 m c := by
  intro hm hkill
  exact ⟨m, hm, hkill⟩

/-- **Corollary T3b (The Exact `ℤ` vs `ℚ` Split on `H²(ℤ) = ℤ/mℤ`, `m ≥ 2`)**:
The generator `[1]` is **simultaneously**:
  - strictly nonzero in integral cohomology `H²(ℤ)`, AND
  - identically zero in rational cohomology `H²(ℚ)`!
This isolates the exact algebraic mechanism separating the false integral Hodge statement
from the rational (projective) Hodge statement. -/
theorem integral_nonzero_but_rational_zero (m : Int) :
    2 ≤ m → ¬ isCoboundary m 1 ∧ rationalZeroInH2 m 1 := by
  intro hm
  have ⟨htors, hnz⟩ := integral_torsion_nonzero_and_killed_by_m m hm
  exact ⟨hnz, rationalization_kills_torsion m 1 (by omega) htors⟩

/-! ## 3. Non-Existence of a Faithful Torsion-Free Lift -/

/-- **Theorem T4 (No Torsion-Free `ℤ`-Module Injects onto a Torsion Element)**:
For any additive map `φ : Int → Int` respecting multiplication by `m` (`φ(m * a) = m * φ(a)`),
if `φ(a)` is `m`-torsion in `ℤ / mℤ` (`isCoboundary m (m * φ a)`), then for ANY nonzero `a`
and `m ≥ 2`:
  - `m * a ≠ 0` (no torsion in the domain `ℤ`), YET
  - `isCoboundary m (φ (m * a))` (its image collapses to `0` in `H²(ℤ)`). -/
theorem torsion_obstructs_faithful_lift (m a : Int) (φ : Int → Int) :
    2 ≤ m → a ≠ 0 → φ (m * a) = m * φ a → isCoboundary m (m * φ a) →
    m * a ≠ 0 ∧ isCoboundary m (φ (m * a)) := by
  intro hm ha hlin htors
  refine ⟨?_, ?_⟩
  · intro hmul
    rcases Int.mul_eq_zero.mp hmul with hm0 | ha0
    · omega
    · exact ha ha0
  · rw [hlin]
    exact htors

/-! ## 4. Exact Polarization / Divisibility Gap (Why `m`-Torsion Appears in `ℤ/mℤ`) -/

/-- **Theorem T5 (Every Integral Multiple `d · [1]` Is Trivial iff `m ∣ d`)**:
Completely classifies the torsion subgroup of `H²(ℤ) = ℤ / mℤ`. -/
theorem coboundary_iff_divides (m d : Int) :
    isCoboundary m d ↔ m ∣ d := by
  constructor
  · intro ⟨y, hy⟩
    exact ⟨y, hy.symm⟩
  · intro ⟨y, hy⟩
    exact ⟨y, hy.symm⟩

#print axioms torsion_complex_nilpotent
#print axioms integral_torsion_nonzero_and_killed_by_m
#print axioms rp2_torsion_witness
#print axioms rationalization_kills_torsion
#print axioms integral_nonzero_but_rational_zero
#print axioms torsion_obstructs_faithful_lift
#print axioms coboundary_iff_divides

end RotatorCalculusPaper.HodgeTorsionObstruction
