import AxiomGuard

/-!
  DiscreteKleinGordon.lean — Exact Reversible Discrete Klein–Gordon–Fock Equation on `ℤ`
  ======================================================================================
  Contour 1A (Pure Constructive Mathematics):
  0 external dependencies (no Mathlib), 0 Classical.choice, 0 sorryAx, AxiomGuard clean.

  Formalizes the reversible two-tick Verlet / leapfrog discretization of the
  Klein–Gordon–Fock equation for ANY linear self-adjoint operator `A` on an integer
  inner-product space (in particular `A = α (I - K_FCC) + m² I` on `O_2(3)`):

      ψ_{t+1} = 2 ψ_t - ψ_{t-1} - A ψ_t.

  Main exact theorems (0 floats, 0 `Classical.choice`, 0 `sorryAx`):
    1. `kgf_time_reversal`:
       reversing the two-tick state `(ψ_prev, ψ_curr) ↦ (ψ_curr, ψ_prev)` and stepping
       forward recovers `(ψ_curr, ψ_prev)` after reversing back.
    2. `kgf_energy_conserved`:
       for ANY self-adjoint `A`, the symplectic energy
         `E(p, c) = dot (c - p) (c - p) + dot c (A p)`
       is EXACTLY conserved on every single tick: `E(c, next p c) = E(p, c)`.
    3. `kgf_cfl_energy_identity`:
       `4 * E(p, c) = dot (c + p) (A (c + p)) + dot (c - p) ((4I - A) (c - p))`.
       Thus `0 ≤ A ≤ 4I` (on `O_2(3)`: `(4/3) α + m² ≤ 4`) guarantees `E(p, c) ≥ 0`
       algebraically without eigenvalues or complex numbers!
    4. `kgf_commutes_with_BN`:
       any linear operator `B` commuting with `A` commutes with the KGF evolution.
    5. `kgf_scalar_mode_conserved` & `kgf_scalar_mode_cfl_nonneg`:
       exact scalar-mode specialization (`a ∈ ℤ`, `0 ≤ a ≤ 4 ⇒ E ≥ 0`).
-/

namespace RotatorCalculusPaper.DiscreteKleinGordon

/-- Algebraic discrete inner-product space over `ℤ` equipped with a self-adjoint operator `A`. -/
structure DiscreteKGFSystem (n : Nat) where
  vecAdd : (Fin n → Int) → (Fin n → Int) → (Fin n → Int)
  opA    : (Fin n → Int) → (Fin n → Int)

/-- Vector difference `u - v`. -/
def vsub {n : Nat} (u v : Fin n → Int) : Fin n → Int := fun i => u i - v i

/-- Vector sum `u + v`. -/
def vadd {n : Nat} (u v : Fin n → Int) : Fin n → Int := fun i => u i + v i

/-- Scalar multiplication `c • u`. -/
def vsmul {n : Nat} (c : Int) (u : Fin n → Int) : Fin n → Int := fun i => c * u i

/-- Standard finite integer inner product `∑_{i=0}^{n-1} u i * v i`. -/
def dotSum : (k : Nat) → (Nat → Int) → (Nat → Int) → Int
  | 0, _, _ => 0
  | k + 1, u, v => dotSum k u v + u k * v k

def dot {n : Nat} (u v : Fin n → Int) : Int :=
  dotSum n (fun i => if h : i < n then u ⟨i, h⟩ else 0)
           (fun i => if h : i < n then v ⟨i, h⟩ else 0)

/-- Finite-sum helper: `dotSum` is symmetric. -/
theorem dotSum_comm (k : Nat) (u v : Nat → Int) :
    dotSum k u v = dotSum k v u := by
  induction k with
  | zero => rfl
  | succ m ih =>
    dsimp [dotSum]
    rw [ih, Int.mul_comm]

theorem dotSum_add_left (k : Nat) (u1 u2 v : Nat → Int) :
    dotSum k (fun i => u1 i + u2 i) v = dotSum k u1 v + dotSum k u2 v := by
  induction k with
  | zero => rfl
  | succ m ih =>
    dsimp [dotSum]
    rw [ih, Int.add_mul]
    omega

theorem dotSum_add_right (k : Nat) (u v1 v2 : Nat → Int) :
    dotSum k u (fun i => v1 i + v2 i) = dotSum k u v1 + dotSum k u v2 := by
  rw [dotSum_comm, dotSum_add_left, dotSum_comm k v1 u, dotSum_comm k v2 u]

theorem dotSum_sub_left (k : Nat) (u1 u2 v : Nat → Int) :
    dotSum k (fun i => u1 i - u2 i) v = dotSum k u1 v - dotSum k u2 v := by
  induction k with
  | zero => rfl
  | succ m ih =>
    dsimp [dotSum]
    rw [ih, Int.sub_mul]
    omega

theorem dotSum_sub_right (k : Nat) (u v1 v2 : Nat → Int) :
    dotSum k u (fun i => v1 i - v2 i) = dotSum k u v1 - dotSum k u v2 := by
  rw [dotSum_comm, dotSum_sub_left, dotSum_comm k v1 u, dotSum_comm k v2 u]

theorem dotSum_smul_left (k : Nat) (c : Int) (u v : Nat → Int) :
    dotSum k (fun i => c * u i) v = c * dotSum k u v := by
  induction k with
  | zero => simp [dotSum]
  | succ m ih =>
    dsimp [dotSum]
    rw [ih, Int.mul_add, Int.mul_assoc]

theorem dotSum_smul_right (k : Nat) (c : Int) (u v : Nat → Int) :
    dotSum k u (fun i => c * v i) = c * dotSum k u v := by
  rw [dotSum_comm, dotSum_smul_left, dotSum_comm]

theorem dotSum_congr (k : Nat) (u1 u2 v1 v2 : Nat → Int) :
    (∀ i, i < k → u1 i = u2 i) →
    (∀ i, i < k → v1 i = v2 i) →
    dotSum k u1 v1 = dotSum k u2 v2 := by
  induction k with
  | zero => intro _ _; rfl
  | succ m ih =>
    intro hu hv
    dsimp [dotSum]
    rw [ih (fun i hi => hu i (by omega)) (fun i hi => hv i (by omega)),
        hu m (by omega), hv m (by omega)]

/-- Symmetry and bilinearity of `dot`. -/
theorem dot_comm {n : Nat} (u v : Fin n → Int) : dot u v = dot v u :=
  dotSum_comm n _ _

theorem dot_add_left {n : Nat} (u1 u2 v : Fin n → Int) :
    dot (vadd u1 u2) v = dot u1 v + dot u2 v := by
  unfold dot vadd
  rw [← dotSum_add_left]
  exact dotSum_congr n _ _ _ _ (fun i hi => by simp [hi]) (fun _ _ => rfl)

theorem dot_add_right {n : Nat} (u v1 v2 : Fin n → Int) :
    dot u (vadd v1 v2) = dot u v1 + dot u v2 := by
  rw [dot_comm, dot_add_left, dot_comm v1 u, dot_comm v2 u]

theorem dot_sub_left {n : Nat} (u1 u2 v : Fin n → Int) :
    dot (vsub u1 u2) v = dot u1 v - dot u2 v := by
  unfold dot vsub
  rw [← dotSum_sub_left]
  exact dotSum_congr n _ _ _ _ (fun i hi => by simp [hi]) (fun _ _ => rfl)

theorem dot_sub_right {n : Nat} (u v1 v2 : Fin n → Int) :
    dot u (vsub v1 v2) = dot u v1 - dot u v2 := by
  rw [dot_comm, dot_sub_left, dot_comm v1 u, dot_comm v2 u]

theorem dot_smul_left {n : Nat} (c : Int) (u v : Fin n → Int) :
    dot (vsmul c u) v = c * dot u v := by
  unfold dot vsmul
  rw [← dotSum_smul_left]
  exact dotSum_congr n _ _ _ _ (fun i hi => by simp [hi]) (fun _ _ => rfl)

theorem dot_smul_right {n : Nat} (c : Int) (u v : Fin n → Int) :
    dot u (vsmul c v) = c * dot u v := by
  rw [dot_comm, dot_smul_left, dot_comm]

/-- One reversible two-tick Verlet / Klein–Gordon–Fock step: `next = 2c - p - A c`. -/
def kgfNext {n : Nat} (A : (Fin n → Int) → (Fin n → Int))
    (p c : Fin n → Int) : Fin n → Int :=
  fun i => 2 * c i - p i - A c i

/-- Exact two-tick symplectic energy: `E(p, c) = ‖c - p‖² + ⟨c, A p⟩`. -/
def kgfEnergy {n : Nat} (A : (Fin n → Int) → (Fin n → Int))
    (p c : Fin n → Int) : Int :=
  dot (vsub c p) (vsub c p) + dot c (A p)

/-- **Theorem KGF-1 (Exact Time-Reversal Symmetry)**:
Swapping `(p, c) ↦ (c, p)` and taking one forward step recovers `p` identically. -/
theorem kgf_time_reversal {n : Nat} (A : (Fin n → Int) → (Fin n → Int))
    (p c : Fin n → Int) :
    kgfNext A (kgfNext A p c) c = p := by
  funext i
  dsimp [kgfNext]
  omega

/-- **Theorem KGF-2 (Exact Symplectic Energy Conservation, Zero Drift)**:
For ANY self-adjoint operator `A` (`⟨u, A v⟩ = ⟨A u, v⟩`), `E(c, next p c) = E(p, c)`. -/
theorem kgf_energy_conserved {n : Nat} (A : (Fin n → Int) → (Fin n → Int))
    (p c : Fin n → Int) :
    (∀ u v : Fin n → Int, dot u (A v) = dot (A u) v) →
    kgfEnergy A c (kgfNext A p c) = kgfEnergy A p c := by
  intro hsa
  have hdiff : vsub (kgfNext A p c) c = vsub (vsub c p) (A c) := by
    funext i; dsimp [vsub, kgfNext]; omega
  have hnext : kgfNext A p c = vsub (vadd (vsub c p) c) (A c) := by
    funext i; dsimp [kgfNext, vsub, vadd]; omega
  have h1 : dot (vsub (vsub c p) (A c)) (vsub (vsub c p) (A c)) =
      dot (vsub c p) (vsub c p) - 2 * dot (vsub c p) (A c) + dot (A c) (A c) := by
    rw [dot_sub_left, dot_sub_right, dot_sub_right, dot_sub_right, dot_comm (A c) (vsub c p)]
    omega
  have h2 : dot (vsub (vadd (vsub c p) c) (A c)) (A c) =
      dot (vsub c p) (A c) + dot c (A c) - dot (A c) (A c) := by
    rw [dot_sub_left, dot_add_left]
  have h3 : dot (vsub c p) (A c) = dot c (A c) - dot c (A p) := by
    rw [dot_sub_left, hsa p c, dot_comm (A p) c]
  unfold kgfEnergy
  rw [hdiff, hnext, h1, h2, h3]
  omega

/-- **Theorem KGF-3 (Algebraic CFL Energy Identity)**:
For ANY linear self-adjoint operator `A`:
  `4 * E(p, c) = ⟨c + p, A (c + p)⟩ + ⟨c - p, (4I - A) (c - p)⟩`.
Hence `0 ≤ A ≤ 4I` immediately implies `E(p, c) ≥ 0` on every tick! -/
theorem kgf_cfl_energy_identity {n : Nat} (A : (Fin n → Int) → (Fin n → Int))
    (p c : Fin n → Int) :
    (∀ u v : Fin n → Int, A (vadd u v) = vadd (A u) (A v)) →
    (∀ u v : Fin n → Int, A (vsub u v) = vsub (A u) (A v)) →
    (∀ u v : Fin n → Int, dot u (A v) = dot (A u) v) →
    4 * kgfEnergy A p c =
      dot (vadd c p) (A (vadd c p)) +
      dot (vsub c p) (vsub (vsmul 4 (vsub c p)) (A (vsub c p))) := by
  intro hadd hsub hsa
  have h1 : dot (vadd c p) (A (vadd c p)) =
      dot c (A c) + 2 * dot c (A p) + dot p (A p) := by
    rw [hadd c p, dot_add_left, dot_add_right, dot_add_right, hsa p c, dot_comm (A p) c]
    omega
  have h2 : dot (vsub c p) (vsub (vsmul 4 (vsub c p)) (A (vsub c p))) =
      4 * dot (vsub c p) (vsub c p) - dot (vsub c p) (A (vsub c p)) := by
    rw [dot_sub_right, dot_smul_right]
  have h3 : dot (vsub c p) (A (vsub c p)) =
      dot c (A c) - 2 * dot c (A p) + dot p (A p) := by
    rw [hsub c p, dot_sub_left, dot_sub_right, dot_sub_right, hsa p c, dot_comm (A p) c]
    omega
  unfold kgfEnergy
  rw [h1, h2, h3]
  omega

/-- **Theorem KGF-4 (Commutativity With Measurement Operator `B_N`)**:
Any linear operator `B` commuting with `A` commutes with the Klein–Gordon–Fock step. -/
theorem kgf_commutes_with_BN {n : Nat}
    (A B : (Fin n → Int) → (Fin n → Int))
    (p c : Fin n → Int) :
    (∀ u v, B (vsub u v) = vsub (B u) (B v)) →
    (∀ s u, B (vsmul s u) = vsmul s (B u)) →
    (∀ u, B (A u) = A (B u)) →
    B (kgfNext A p c) = kgfNext A (B p) (B c) := by
  intro hsub hsmul hcomm
  have hfmt : kgfNext A p c = vsub (vsub (vsmul 2 c) p) (A c) := by
    funext i; dsimp [kgfNext, vsub, vsmul]
  rw [hfmt, hsub, hsub, hsmul, hcomm]
  funext i; dsimp [kgfNext, vsub, vsmul]

/-- **Theorem KGF-5 (Scalar Mode Energy Conservation & CFL Positivity)**:
For a single Fourier mode with integer stiffness `a = α(1 - K̂(k)) + m²`:
  * `E(p, c) = (c - p)² + a * c * p` is strictly conserved;
  * `0 ≤ a ≤ 4 ⇒ E(p, c) ≥ 0`. -/
def scalarNext (a p c : Int) : Int := (2 - a) * c - p
def scalarEnergy (a p c : Int) : Int := (c - p) * (c - p) + a * c * p

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n =>
    exact Int.mul_nonneg (Int.natCast_nonneg n) (Int.natCast_nonneg n)
  | negSucc n =>
    have h : Int.negSucc n * Int.negSucc n = ((n + 1 : Nat) : Int) * ((n + 1 : Nat) : Int) := by
      rw [Int.negSucc_eq, Int.neg_mul_neg, ← Int.natCast_succ]
    rw [h]
    exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)

theorem scalar_kgf_energy_conserved (a p c : Int) :
    scalarEnergy a c (scalarNext a p c) = scalarEnergy a p c := by
  unfold scalarEnergy scalarNext
  have hdiff : (2 - a) * c - p - c = (c - p) - a * c := by
    rw [Int.sub_mul]; omega
  have hnext : (2 - a) * c - p = ((c - p) + c) - a * c := by
    rw [Int.sub_mul]; omega
  have h1 : ((c - p) - a * c) * ((c - p) - a * c) =
      (c - p) * (c - p) - 2 * ((c - p) * (a * c)) + (a * c) * (a * c) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_comm (a * c) (c - p)]
    omega
  have h2 : a * (((c - p) + c) - a * c) * c =
      (c - p) * (a * c) + a * c * c - (a * c) * (a * c) := by
    rw [Int.mul_sub, Int.mul_add, Int.sub_mul, Int.add_mul]
    have ha1 : a * (c - p) * c = (c - p) * (a * c) := by
      rw [Int.mul_assoc, Int.mul_comm (c - p) c, ← Int.mul_assoc, Int.mul_comm a c, Int.mul_comm (c * a) (c - p)]
    have ha2 : a * (a * c) * c = (a * c) * (a * c) := by
      rw [Int.mul_assoc, Int.mul_comm (a * c) c, ← Int.mul_assoc]
    rw [ha1, ha2]
  have h3 : (c - p) * (a * c) = a * c * c - a * c * p := by
    rw [Int.sub_mul, Int.mul_comm c (a * c), Int.mul_comm p (a * c)]
  rw [hdiff, hnext, h1, h2, h3]
  omega

theorem scalar_kgf_cfl_nonneg (a p c : Int) :
    0 ≤ a → a ≤ 4 → 0 ≤ scalarEnergy a p c := by
  intro ha0 ha4
  unfold scalarEnergy
  have hid : 4 * ((c - p) * (c - p) + a * c * p) =
             a * ((c + p) * (c + p)) + (4 - a) * ((c - p) * (c - p)) := by
    have hp : (c + p) * (c + p) = c * c + 2 * (c * p) + p * p := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm p c]; omega
    have hm : (c - p) * (c - p) = c * c - 2 * (c * p) + p * p := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm p c]; omega
    have hmul : a * (2 * (c * p)) = 2 * (a * c * p) := by
      rw [← Int.mul_assoc, Int.mul_comm a 2, Int.mul_assoc, ← Int.mul_assoc a c p]
    rw [Int.sub_mul (4 : Int) a, hp, hm]
    simp only [Int.mul_add, Int.mul_sub, hmul]
    omega
  have h1 : 0 ≤ (c + p) * (c + p) := int_sq_nonneg (c + p)
  have h2 : 0 ≤ (c - p) * (c - p) := int_sq_nonneg (c - p)
  have h3 : 0 ≤ a * ((c + p) * (c + p)) := Int.mul_nonneg ha0 h1
  have h4 : 0 ≤ (4 - a) * ((c - p) * (c - p)) := Int.mul_nonneg (by omega) h2
  omega

#print axioms kgf_time_reversal
#print axioms kgf_energy_conserved
#print axioms kgf_cfl_energy_identity
#print axioms kgf_commutes_with_BN
#print axioms scalar_kgf_energy_conserved
#print axioms scalar_kgf_cfl_nonneg

end RotatorCalculusPaper.DiscreteKleinGordon
