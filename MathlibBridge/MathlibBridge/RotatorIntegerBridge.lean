/-
  MathlibBridge/RotatorIntegerBridge.lean
  Contour 2 (`MathlibBridge`):
  Mathlib bridge for the integer presentation of the discrete phase algebra
  (`Z_{4Q}` in Contour 1 is represented by `Int`-valued functions with the centered
  periodic wrap `wrapRing`, not by a `ZMod` quotient ring).

  We record two facts using Mathlib's `ZMod` and tactics:
  1. `wrapRing` is periodic with period `nRing d = 4 * quarterPeriod d`;
  2. `wrapRing` represents the same residue class as `x` in Mathlib's `ZMod`.
-/

import RotatorQuadrature
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

-- Contour 1's AxiomGuard linter is active by default; the classical Contour 2 is allowed
-- to use Mathlib's classical axioms (`Classical.choice`), as documented in `lean/README.md`.
set_option AxiomGuard.enforce false

namespace DqmMathlibBridge

open RotatorCalculusPaper

/-- Centered wrap on the integer phase presentation is periodic with period
    `nRing d = 4 * quarterPeriod d`. -/
theorem wrapRing_periodic (d : Nat) (x : Int) :
    wrapRing d (x + (nRing d : Int)) = wrapRing d x := by
  unfold wrapRing
  have h : ((halfPeriod d : Int) - (x + (nRing d : Int))) =
      ((halfPeriod d : Int) - x) + (nRing d : Int) * (-1) := by ring
  rw [h, Int.add_mul_emod_self_left]

/-- The integer wrap `wrapRing d x` maps to the same Mathlib `ZMod` residue class as `x`. -/
theorem wrapRing_zmod_cast (d : Nat) (x : Int) :
    ((wrapRing d x : Int) : ZMod (nRing d)) = (x : ZMod (nRing d)) := by
  rw [ZMod.intCast_eq_intCast_iff]
  rw [Int.modEq_iff_dvd]
  refine ⟨-(((halfPeriod d : Int) - x) / (nRing d : Int)), ?_⟩
  unfold wrapRing
  have h := Int.emod_add_mul_ediv ((halfPeriod d : Int) - x) (nRing d : Int)
  linear_combination h

/-- Projective cosine `projC d` is periodic with period `nRing d`. -/
theorem projC_periodic (d : Nat) (phi : Int) :
    projC d (phi + (nRing d : Int)) = projC d phi := by
  unfold projC
  rw [wrapRing_periodic]

/-- Projective sine `projS d` is periodic with period `nRing d`. -/
theorem projS_periodic (d : Nat) (phi : Int) :
    projS d (phi + (nRing d : Int)) = projS d phi := by
  unfold projS projC
  rw [show phi + (nRing d : Int) - (quarterPeriod d : Int) =
      (phi - (quarterPeriod d : Int)) + (nRing d : Int) by ring]
  rw [wrapRing_periodic]

end DqmMathlibBridge
