import AxiomGuard
import HodgePlaquette4D

/-!
  HodgePluckerND.lean — Arbitrary-Dimension `d ≥ 4` Plücker–Klein & Bogomolny Certifier
  ======================================================================================
  Contour 1A (Pure Constructive Mathematics):
  0 external dependencies (no Mathlib), 0 Classical.choice, 0 sorryAx, AxiomGuard clean.

  Generalizes `HodgePlaquette4D.lean` from `d = 4` to **arbitrary dimension `d`** by
  restricting any 2-form `F : Nat → Nat → Int` onto any coordinate quadruple `(i, j, k, l)`:

    1. **Simple Bivector Vanishing (`plucker_nd_simple_bivector_vanishes`):**
       For ANY `u, v : Nat → Int` and ANY `(i, j, k, l)`, `plucker4 (wedgeND u v) i j k l = 0`.
    2. **Non-Decomposability Certificate (`plucker_nd_non_decomposable_cert`):**
       A single quadruple `(i, j, k, l)` with `plucker4 F i j k l ≠ 0` certifies that `F`
       cannot be written as ANY simple 2-plane `u ∧ v` in ANY dimension `d ≥ 4`.
    3. **Two-Plane Cross-Wedge Identity (`plucker_nd_two_planes_eq_cross_wedge`):**
       `plucker4 (u ∧ v + p ∧ q) i j k l = wedge4 (restrict4 (u ∧ v)) (restrict4 (p ∧ q))`.
    4. **Pointwise & Summed Bogomolny Bounds (`plucker_nd_sum_bogomolny_bound`):**
       Across ANY finite list of quadruples `quads`,
         `-∑ norm2(restrict4 F q) ≤ 2 * ∑ plucker4 F q ≤ ∑ norm2(restrict4 F q)`.
-/

namespace RotatorCalculusPaper.HodgePluckerND

open RotatorCalculusPaper.HodgePlaquette4D

/-- Arbitrary-dimension exterior product `(u ∧ v)(i, j) = u(i)*v(j) - u(j)*v(i)`. -/
def wedgeND (u v : Nat → Int) (i j : Nat) : Int :=
  u i * v j - u j * v i

/-- Pointwise sum of two arbitrary-dimension 2-forms. -/
def addND (F G : Nat → Nat → Int) (i j : Nat) : Int :=
  F i j + G i j

/-- Restrict an arbitrary-dimension 2-form onto the coordinate 4-plane `(i, j, k, l)`. -/
def restrict4 (F : Nat → Nat → Int) (i j k l : Nat) : Form2D4 :=
  ⟨F i j, F i k, F i l, F j k, F j l, F k l⟩

/-- Plücker–Klein 4-index relation `F_{ij} F_{kl} - F_{ik} F_{jl} + F_{il} F_{jk}`. -/
def plucker4 (F : Nat → Nat → Int) (i j k l : Nat) : Int :=
  instanton4 (restrict4 F i j k l)

/-- Restriction commutes with addition. -/
theorem restrict4_add (F G : Nat → Nat → Int) (i j k l : Nat) :
    restrict4 (addND F G) i j k l = add2 (restrict4 F i j k l) (restrict4 G i j k l) := by
  rfl

/-- Restriction of `wedgeND u v` equals `wedgeVec` on `(i, j, k, l)`. -/
theorem restrict4_wedgeND (u v : Nat → Int) (i j k l : Nat) :
    restrict4 (wedgeND u v) i j k l =
    wedgeVec (u i) (u j) (u k) (u l) (v i) (v j) (v k) (v l) := by
  rfl

/-- **Theorem PND-1 (All Plücker Relations Vanish on Every Simple 2-Plane in Any `d`)**. -/
theorem plucker_nd_simple_bivector_vanishes (u v : Nat → Int) (i j k l : Nat) :
    plucker4 (wedgeND u v) i j k l = 0 := by
  unfold plucker4
  rw [restrict4_wedgeND]
  exact plucker_simple_bivector_vanishes (u i) (u j) (u k) (u l) (v i) (v j) (v k) (v l)

/-- **Theorem PND-2 (Single-Quadruple Non-Decomposability Certificate)**:
If `plucker4 F i j k l ≠ 0` on ANY single quadruple `(i, j, k, l)`, then `F` is NOT
equal to `wedgeND u v` for ANY vectors `u, v : Nat → Int` in ANY dimension `d ≥ 4`. -/
theorem plucker_nd_non_decomposable_cert
    (F : Nat → Nat → Int) (i j k l : Nat) :
    plucker4 F i j k l ≠ 0 → ∀ (u v : Nat → Int), F ≠ wedgeND u v := by
  intro hne u v heq
  apply hne
  rw [heq]
  exact plucker_nd_simple_bivector_vanishes u v i j k l

/-- **Theorem PND-3 (Two-Plane Instanton Charge in Arbitrary `d`)**. -/
theorem plucker_nd_two_planes_eq_cross_wedge
    (u v p q : Nat → Int) (i j k l : Nat) :
    plucker4 (addND (wedgeND u v) (wedgeND p q)) i j k l =
    wedge4 (restrict4 (wedgeND u v) i j k l) (restrict4 (wedgeND p q) i j k l) := by
  unfold plucker4
  rw [restrict4_add, restrict4_wedgeND, restrict4_wedgeND]
  exact two_simple_planes_instanton_eq_wedge
    (u i) (u j) (u k) (u l) (v i) (v j) (v k) (v l)
    (p i) (p j) (p k) (p l) (q i) (q j) (q k) (q l)

/-- **Theorem PND-4 (Pointwise Bogomolny Bound on Every Quadruple `(i, j, k, l)`)**. -/
theorem plucker_nd_bogomolny_bound (F : Nat → Nat → Int) (i j k l : Nat) :
    -norm2Form (restrict4 F i j k l) ≤ 2 * plucker4 F i j k l ∧
    2 * plucker4 F i j k l ≤ norm2Form (restrict4 F i j k l) := by
  have h := bogomolny_identities_and_bound (restrict4 F i j k l)
  exact ⟨h.2.2.1, h.2.2.2⟩

/-- Sum of Plücker charges across a finite list of coordinate quadruples. -/
def sumPlucker4 (F : Nat → Nat → Int) : List (Nat × Nat × Nat × Nat) → Int
  | [] => 0
  | (i, j, k, l) :: rest => plucker4 F i j k l + sumPlucker4 F rest

/-- Sum of restricted squared norms across a finite list of coordinate quadruples. -/
def sumNorm24 (F : Nat → Nat → Int) : List (Nat × Nat × Nat × Nat) → Int
  | [] => 0
  | (i, j, k, l) :: rest => norm2Form (restrict4 F i j k l) + sumNorm24 F rest

/-- **Theorem PND-5 (Summed Bogomolny Bound Across Any Finite Set of 4-Planes)**:
For ANY 2-form `F` and ANY finite list `quads` of coordinate quadruples:
  `-sumNorm24 F quads ≤ 2 * sumPlucker4 F quads ≤ sumNorm24 F quads`. -/
theorem plucker_nd_sum_bogomolny_bound
    (F : Nat → Nat → Int) (quads : List (Nat × Nat × Nat × Nat)) :
    -sumNorm24 F quads ≤ 2 * sumPlucker4 F quads ∧
    2 * sumPlucker4 F quads ≤ sumNorm24 F quads := by
  induction quads with
  | nil =>
    dsimp [sumNorm24, sumPlucker4]
    exact ⟨by decide, by decide⟩
  | cons q rest ih =>
    rcases q with ⟨i, j, k, l⟩
    dsimp [sumNorm24, sumPlucker4]
    have hq := plucker_nd_bogomolny_bound F i j k l
    rw [Int.mul_add]
    constructor
    · have := Int.add_le_add hq.1 ih.1
      rw [Int.neg_add]
      exact this
    · exact Int.add_le_add hq.2 ih.2

#print axioms plucker_nd_simple_bivector_vanishes
#print axioms plucker_nd_non_decomposable_cert
#print axioms plucker_nd_two_planes_eq_cross_wedge
#print axioms plucker_nd_bogomolny_bound
#print axioms plucker_nd_sum_bogomolny_bound

end RotatorCalculusPaper.HodgePluckerND
