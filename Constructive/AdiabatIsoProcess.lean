import AxiomGuard

/-!
  AdiabatIsoProcess.lean — Logarithm-Free Discrete Adiabat, Integrating Factor & Frobenius 3D
  ============================================================================================
  Contour 1A (Pure Constructive Mathematics):
  0 external dependencies (no Mathlib), 0 Classical.choice, 0 sorryAx, AxiomGuard clean.

  Formalizes the exact algebraic bridge between microstate counting on `M`, macroscopic
  isoprocesses (isocurves / principal ideals `⟨P^f V^{f+2} - C⟩`), and Frobenius
  integrability `ω ∧ dω = 0`:

    1. **Adiabat Without Logarithms (`adiabat_from_microstate_and_virial`):**
       From microstate conservation `V² * U^f = C₀` and the virial law `2 * U = f * P * V`,
         `f^f * (P^f * V^(f + 2)) = 2^f * C₀`
       for every `f : Nat` (no `ln`, no `ℝ`, no division).
    2. **Gas Specializations:**
       - monoatomic (`f = 3`, `γ = 5/3`): `27 * (P^3 * V^5) = 8 * C₀`,
       - diatomic   (`f = 5`, `γ = 7/5`): `3125 * (P^5 * V^7) = 32 * C₀`,
       - photon     (`f = 6`, `γ = 4/3`): `46656 * (P^6 * V^8) = 64 * C₀`.
    3. **Polynomial Integrating Factor (`adiabat_integrating_factor`):**
       Exact factorization `P^(q-1) * V^(p-1) * (q * V * dP + p * P * dV) = d(P^q V^p)`.
    4. **3D Frobenius Integrability (`frobenius3_integrable_of_rescaled_grad`):**
       Any Pfaffian 1-form `ω = T · ∇f` (with `curl = ∇T × ∇f`) satisfies `ω · curl = 0`
       identically (Carathéodory condition for entropy level sets `f = const`).
    5. **Non-Integrable Witness (`frobenius3_contact_non_integrable`):**
       The contact form `ω = (1, 0, y)` with `dω = (1, 0, 0)` has `ω · dω = 1 ≠ 0`
       (no global level-set potential exists).
-/

namespace RotatorCalculusPaper.AdiabatIsoProcess

/-- **Theorem A1 (Logarithm-Free Adiabat From Microstate Counting & Virial Law)**:
For any number of quadratic degrees of freedom `f : Nat`, if `2 * U = f * P * V` and
`V^2 * U^f = C0`, then `f^f * (P^f * V^(f + 2)) = 2^f * C0` identically in `ℤ`. -/
theorem adiabat_from_microstate_and_virial (f : Nat) (P V U C0 : Int) :
    2 * U = (f : Int) * P * V →
    V ^ 2 * U ^ f = C0 →
    (f : Int) ^ f * (P ^ f * V ^ (f + 2)) = (2 : Int) ^ f * C0 := by
  intro hvir hmicro
  have hpow : (2 * U) ^ f = ((f : Int) * P * V) ^ f := congrArg (fun x => x ^ f) hvir
  rw [Int.mul_pow, Int.mul_pow, Int.mul_pow] at hpow
  have hmul : V ^ 2 * ((2 : Int) ^ f * U ^ f) = V ^ 2 * ((f : Int) ^ f * P ^ f * V ^ f) :=
    congrArg (fun x => V ^ 2 * x) hpow
  have hlhs : V ^ 2 * ((2 : Int) ^ f * U ^ f) = (2 : Int) ^ f * C0 := by
    rw [Int.mul_left_comm (V ^ 2) ((2 : Int) ^ f) (U ^ f), hmicro]
  have hrhs : V ^ 2 * ((f : Int) ^ f * P ^ f * V ^ f) = (f : Int) ^ f * (P ^ f * V ^ (f + 2)) := by
    have hv : V ^ (f + 2) = V ^ f * V ^ 2 := Int.pow_add V f 2
    rw [hv]
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  rw [← hrhs, ← hmul, hlhs]

/-- **Corollary A2a (Monoatomic 3D Gas, `f = 3`, `γ = 5/3`): `27 * P³ V⁵ = 8 * C₀`**. -/
theorem adiabat_monoatomic_3d (P V U C0 : Int) :
    2 * U = 3 * P * V →
    V ^ 2 * U ^ 3 = C0 →
    27 * (P ^ 3 * V ^ 5) = 8 * C0 := by
  intro hvir hmicro
  have h := adiabat_from_microstate_and_virial 3 P V U C0 hvir hmicro
  have h3 : ((3 : Nat) : Int) ^ 3 = 27 := by decide
  have h2 : (2 : Int) ^ 3 = 8 := by decide
  rw [h3, h2] at h
  exact h

/-- **Corollary A2b (Diatomic Gas, `f = 5`, `γ = 7/5`): `3125 * P⁵ V⁷ = 32 * C₀`**. -/
theorem adiabat_diatomic_5d (P V U C0 : Int) :
    2 * U = 5 * P * V →
    V ^ 2 * U ^ 5 = C0 →
    3125 * (P ^ 5 * V ^ 7) = 32 * C0 := by
  intro hvir hmicro
  have h := adiabat_from_microstate_and_virial 5 P V U C0 hvir hmicro
  have h5 : ((5 : Nat) : Int) ^ 5 = 3125 := by decide
  have h2 : (2 : Int) ^ 5 = 32 := by decide
  rw [h5, h2] at h
  exact h

/-- **Corollary A2c (Photon / Polyatomic Gas, `f = 6`, `γ = 4/3`): `46656 * P⁶ V⁸ = 64 * C₀`**. -/
theorem adiabat_photon_6d (P V U C0 : Int) :
    2 * U = 6 * P * V →
    V ^ 2 * U ^ 6 = C0 →
    46656 * (P ^ 6 * V ^ 8) = 64 * C0 := by
  intro hvir hmicro
  have h := adiabat_from_microstate_and_virial 6 P V U C0 hvir hmicro
  have h6 : ((6 : Nat) : Int) ^ 6 = 46656 := by decide
  have h2 : (2 : Int) ^ 6 = 64 := by decide
  rw [h6, h2] at h
  exact h

/-- **Theorem A3 (Polynomial Integrating Factor for `d(P^q V^p)`)**:
For any positive integer exponents `p, q : Nat` (`1 ≤ p`, `1 ≤ q`):
  `P^(q-1) * V^(p-1) * (q * V * dP + p * P * dV) = q * P^(q-1) * V^p * dP + p * P^q * V^(p-1) * dV`. -/
theorem adiabat_integrating_factor (p q : Nat) (P V dP dV : Int) :
    1 ≤ p → 1 ≤ q →
    P ^ (q - 1) * V ^ (p - 1) * ((q : Int) * V * dP + (p : Int) * P * dV) =
    (q : Int) * P ^ (q - 1) * V ^ p * dP + (p : Int) * P ^ q * V ^ (p - 1) * dV := by
  intro hp hq
  have hp_eq : V ^ p = V ^ (p - 1) * V := by
    have hsub : (p - 1) + 1 = p := by omega
    calc
      V ^ p = V ^ ((p - 1) + 1) := by rw [hsub]
      _ = V ^ (p - 1) * V := Int.pow_succ V (p - 1)
  have hq_eq : P ^ q = P ^ (q - 1) * P := by
    have hsub : (q - 1) + 1 = q := by omega
    calc
      P ^ q = P ^ ((q - 1) + 1) := by rw [hsub]
      _ = P ^ (q - 1) * P := Int.pow_succ P (q - 1)
  rw [hp_eq, hq_eq, Int.mul_add]
  have ht1 :
      P ^ (q - 1) * V ^ (p - 1) * ((q : Int) * V * dP) =
      (q : Int) * P ^ (q - 1) * (V ^ (p - 1) * V) * dP := by
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  have ht2 :
      P ^ (q - 1) * V ^ (p - 1) * ((p : Int) * P * dV) =
      (p : Int) * (P ^ (q - 1) * P) * V ^ (p - 1) * dV := by
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  rw [ht1, ht2]

/-- 3D Frobenius coefficient `ω ∧ dω = ω · curl(ω)`. -/
def frobenius3 (wx wy wz cx cy cz : Int) : Int :=
  wx * cx + wy * cy + wz * cz

/-- Cross product `a × b` in `ℤ³`. -/
def cross3 (ax ay az bx by_ bz : Int) : Int × Int × Int :=
  (ay * bz - az * by_, az * bx - ax * bz, ax * by_ - ay * bx)

/-- **Theorem A4 (Carathéodory / Frobenius Integrability of Rescaled Gradients)**:
For any scalar integrating factor `T`, gradient `∇f = (fx, fy, fz)`, and temperature
gradient `∇T = (Tx, Ty, Tz)`, the Pfaffian 1-form `ω = T · ∇f` with `curl(ω) = ∇T × ∇f`
satisfies `ω ∧ dω = 0` identically (so entropy level sets `f = const` exist). -/
theorem frobenius3_integrable_of_rescaled_grad
    (T fx fy fz Tx Ty Tz : Int) :
    let c := cross3 Tx Ty Tz fx fy fz;
    frobenius3 (T * fx) (T * fy) (T * fz) c.1 c.2.1 c.2.2 = 0 := by
  dsimp only [frobenius3, cross3]
  simp only [Int.mul_sub, Int.mul_comm, Int.mul_left_comm]
  omega

/-- **Theorem A5 (Non-Integrable Contact Form Witness)**:
The standard 3D contact form `ω = (1, 0, y)` with `curl(ω) = (1, 0, 0)` has
`frobenius3 = 1 ≠ 0` — no global integrating factor or entropy level surface exists. -/
theorem frobenius3_contact_non_integrable :
    frobenius3 1 0 0 1 0 0 = 1 ∧ frobenius3 1 0 0 1 0 0 ≠ 0 := by
  decide

#print axioms adiabat_from_microstate_and_virial
#print axioms adiabat_monoatomic_3d
#print axioms adiabat_diatomic_5d
#print axioms adiabat_photon_6d
#print axioms adiabat_integrating_factor
#print axioms frobenius3_integrable_of_rescaled_grad
#print axioms frobenius3_contact_non_integrable

end RotatorCalculusPaper.AdiabatIsoProcess
