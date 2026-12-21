/-
  MathlibBridge/CatalanBridge.lean
  Contour 2 (`MathlibBridge`):
  Short Mathlib-style proof of the unique solution of `1 + 2^d = d^2` and its
  bridge to `MtCarrier.CatalanLock` from Contour 1.
-/

import MtCarrier.Spec
import Mathlib.Tactic

-- Contour 1's AxiomGuard linter is active by default; the classical Contour 2 is allowed
-- to use Mathlib's classical axioms (`Classical.choice`), as documented in `lean/README.md`.
set_option AxiomGuard.enforce false

namespace DqmMathlibBridge

/-- The Diophantine lock `1 + 2^d = d * d` has the unique solution `d = 3`. -/
theorem catalan_pow_eq_iff (d : Nat) : 1 + 2 ^ d = d * d ↔ d = 3 := by
  constructor
  · intro h
    have hbound : ∀ k : Nat, (k + 6) * (k + 6) < 1 + 2 ^ (k + 6) := by
      intro k
      induction k with
      | zero => norm_num
      | succ k ih =>
        have hpow : 2 ^ (k + 1 + 6) = 2 * 2 ^ (k + 6) := by
          rw [show k + 1 + 6 = (k + 6) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
        have hquad : (k + 1 + 6) * (k + 1 + 6) < 2 * ((k + 6) * (k + 6)) := by
          nlinarith
        have hpos : 0 < (k + 6) * (k + 6) := by positivity
        omega
    rcases lt_or_ge d 6 with hlt | hge
    · interval_cases d <;> omega
    · have hk : ∃ k, d = k + 6 := ⟨d - 6, by omega⟩
      rcases hk with ⟨k, rfl⟩
      have := hbound k
      omega
  · rintro rfl
    norm_num

/-- Bridge of `MtCarrier.CatalanLock` from Contour 1 to the Mathlib-style lock theorem. -/
theorem catalanLock_iff_three (d : Nat) : MtCarrier.CatalanLock d ↔ d = 3 := by
  unfold MtCarrier.CatalanLock
  exact catalan_pow_eq_iff d

end DqmMathlibBridge
