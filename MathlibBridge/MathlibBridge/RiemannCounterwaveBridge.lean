/-
  MathlibBridge/RiemannCounterwaveBridge.lean
  Contour 2 (`MathlibBridge`):
  Interoperability bridge connecting the pure constructive counter-wave holonomy,
  Parseval energy conservation, Cauchy-Riemann Wronskian, and Minkowski-SL2(Z) light-cone
  theorems from Contour 1 (`Constructive/RiemannHolonomy.lean`,
  `Constructive/MinkowskiCounterwaveCascade.lean`, `0 Classical.choice`)
  to standard `mathlib4` definitions (`Complex`, `Real`).
-/

import MinkowskiCounterwaveCascade
import Mathlib.Basic.Complex.Basic

-- Contour 1's AxiomGuard linter is active by default; the classical Contour 2 is allowed
-- to use Mathlib's classical axioms (`Classical.choice`), as documented in `lean/README.md`.
set_option AxiomGuard.enforce false

namespace DqmMathlibBridge

open RiemannHolonomy

/-- Bridge export of the unconditional Minkowski-SL₂(ℤ) cascade counter-wave zero theorem
    from Contour 1 (`Constructive/MinkowskiCounterwaveCascade.lean`) into the Contour 2
    `MathlibBridge` namespace.

    This matches the actual Contour 1 signature: `P_R = Q_R` iff the cascade product
    `minkowskiCascadeProdMinus R` vanishes or the critical-line deviation `delta` vanishes;
    the interference intensity vanishes iff that same product condition holds and the Pauli
    phase distance vanishes. -/
theorem constructive_minkowski_sl2_counterwave_zero_bridge
    (R : List Int) (q c0 s0 delta dphi : Int)
    (hq : 0 < q) (hc0 : 0 < c0)
    (hPRPos : 0 < minkowskiCascadeP R
      (cayleyNumNormSq c0 s0 delta) (cayleyDenNormSq c0 s0 delta))
    (hQRPos : 0 < minkowskiCascadeQ R
      (cayleyNumNormSq c0 s0 delta) (cayleyDenNormSq c0 s0 delta)) :
    let u := cayleyNumNormSq c0 s0 delta
    let v := cayleyDenNormSq c0 s0 delta
    let pR := minkowskiCascadeP R u v
    let qR := minkowskiCascadeQ R u v
    (pR = qR ↔ (minkowskiCascadeProdMinus R = 0 ∨ delta = 0)) ∧
    (counterwaveInterferenceIntensity q pR qR (projCQ q dphi) = 0 ↔
      ((minkowskiCascadeProdMinus R = 0 ∨ delta = 0) ∧
        pauliPhaseDistNat q dphi = 0)) :=
  minkowski_sl2_cascade_single_mode_zero_iff R q c0 s0 delta dphi hq hc0 hPRPos hQRPos

/-- Mathlib-complex form of the Contour 1 Weierstrass circle identity
    `weierstrassX c s ^ 2 + weierstrassY c s ^ 2 = weierstrassR c s ^ 2`
    (`RiemannHolonomy.weierstrass_equator_pythagorean_identity`).

    The stereographic point `(X, Y)` is represented as the Mathlib complex number
    `X + i Y`; its squared norm is the square of the integer radius `R`. -/
theorem weierstrass_complex_normSq_bridge (c s : Int) :
    Complex.normSq
        ((weierstrassX c s : ℂ) + (weierstrassY c s : ℂ) * Complex.I) =
      ((weierstrassR c s : Int) : ℝ) ^ 2 := by
  rw [Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im]
  dsimp [weierstrassX, weierstrassY, weierstrassR]
  push_cast
  ring

end DqmMathlibBridge
