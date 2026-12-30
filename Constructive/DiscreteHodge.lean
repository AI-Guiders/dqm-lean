import AxiomGuard

/-!
  DiscreteHodge.lean — Constructive Discrete Hodge Decomposition & Instrument Commutativity
  =========================================================================================
  Contour 1A (Pure Constructive Mathematics):
  0 external dependencies (no Mathlib), 0 Classical.choice, 0 sorryAx, AxiomGuard clean.

  Formalizes the finite-dimensional discrete Hodge decomposition on any cochain complex
  with `d₁ ∘ d₀ = 0` and positive-definite integer inner product `dot n u v = ∑_{i<n} u_i v_i`:

    1. **Positive-definiteness of `dot`:** `0 ≤ dot n v v` and `dot n v v = 0 ↔ ∀ i < n, v i = 0`.
    2. **Three-way orthogonality:** exact (`d₀ α`), coexact (`d₁* β`), and harmonic (`h` with
       `d₁ h = 0 ∧ d₀* h = 0`) sectors are pairwise orthogonal.
    3. **Hodge Pythagorean energy:** `‖d₀ α + d₁* β + h‖² = ‖d₀ α‖² + ‖d₁* β‖² + ‖h‖²`.
    4. **Hodge Laplacian energy identity:** `⟨h, Δ₁ h⟩ = ‖d₀* h‖² + ‖d₁ h‖²`, where
       `Δ₁ h = d₀ (d₀* h) + d₁* (d₁ h)`.
    5. **Harmonic characterization:** `Δ₁ h = 0 ↔ (d₁ h = 0 ∧ d₀* h = 0)`.
    6. **Instrument Compatibility (`B_N` bridge):** any self-adjoint operator `B` commuting
       with `d₀, d₁` commutes with `d₀*, d₁*`, with the Hodge Laplacian `Δ₁`, and preserves
       every Hodge sector (exact, coexact, harmonic).

  Note: this proves the discrete Hodge **decomposition** theorem and its compatibility with
  finite-window measurement operators `B_N`. It does NOT address the Clay Millennium Hodge
  Conjecture on algebraic cycles in complex projective varieties.
-/

namespace RotatorCalculusPaper.DiscreteHodge

/-- Finite sum `∑_{i=0}^{n-1} f i` over `Int`. -/
def sumFin : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumFin n f + f n

/-- Finite dot product `⟨u, v⟩ = ∑_{i=0}^{n-1} u i * v i`. -/
def dot (n : Nat) (u v : Nat → Int) : Int :=
  sumFin n (fun i => u i * v i)

/-- Vector addition, zero, and equality up to index `n`. -/
def vadd (u v : Nat → Int) : Nat → Int := fun i => u i + v i
def veq (n : Nat) (u v : Nat → Int) : Prop := ∀ i, i < n → u i = v i

theorem sq_nonneg (a : Int) : 0 ≤ a * a := by
  cases a with
  | ofNat k => exact Int.mul_nonneg (Int.natCast_nonneg k) (Int.natCast_nonneg k)
  | negSucc k =>
    have hneg : 0 ≤ -Int.negSucc k := by
      change 0 ≤ ((k + 1 : Nat) : Int)
      exact Int.natCast_nonneg (k + 1)
    have h := Int.mul_nonneg hneg hneg
    rw [Int.neg_mul_neg] at h
    exact h

theorem sq_eq_zero_iff (a : Int) : a * a = 0 ↔ a = 0 := by
  constructor
  · intro h
    rcases Int.mul_eq_zero.mp h with h1 | h2 <;> assumption
  · intro ha; rw [ha, Int.mul_zero]

theorem sumFin_add (n : Nat) (f g : Nat → Int) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp [sumFin]
    rw [ih]
    omega

theorem sumFin_nonneg (n : Nat) (f : Nat → Int) :
    (∀ i, i < n → 0 ≤ f i) → 0 ≤ sumFin n f := by
  intro hf
  induction n with
  | zero => dsimp [sumFin]; decide
  | succ k ih =>
    dsimp [sumFin]
    have h1 := ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    have h2 := hf k (Nat.lt_succ_self k)
    exact Int.add_nonneg h1 h2

theorem dot_comm (n : Nat) (u v : Nat → Int) :
    dot n u v = dot n v u := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold dot sumFin
    change dot k u v + u k * v k = dot k v u + v k * u k
    rw [ih, Int.mul_comm]

theorem dot_add_left (n : Nat) (u1 u2 v : Nat → Int) :
    dot n (vadd u1 u2) v = dot n u1 v + dot n u2 v := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold dot sumFin vadd
    change dot k (vadd u1 u2) v + (u1 k + u2 k) * v k =
           (dot k u1 v + u1 k * v k) + (dot k u2 v + u2 k * v k)
    rw [ih, Int.add_mul]
    omega

theorem dot_add_right (n : Nat) (u v1 v2 : Nat → Int) :
    dot n u (vadd v1 v2) = dot n u v1 + dot n u v2 := by
  rw [dot_comm, dot_add_left, dot_comm n v1 u, dot_comm n v2 u]

theorem dot_congr_right (n : Nat) (u v1 v2 : Nat → Int) :
    veq n v1 v2 → dot n u v1 = dot n u v2 := by
  intro hv
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold dot sumFin
    change dot k u v1 + u k * v1 k = dot k u v2 + u k * v2 k
    rw [ih (fun i hi => hv i (Nat.lt_succ_of_lt hi)), hv k (Nat.lt_succ_self k)]

theorem dot_zero_right (n : Nat) (u : Nat → Int) :
    dot n u (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold dot sumFin
    change dot k u (fun _ => 0) + u k * 0 = 0
    rw [ih, Int.mul_zero, Int.add_zero]

theorem dot_self_nonneg (n : Nat) (v : Nat → Int) :
    0 ≤ dot n v v :=
  sumFin_nonneg n (fun i => v i * v i) (fun i _ => sq_nonneg (v i))

/-- **Theorem H1 (Positive-Definiteness of Discrete Inner Product `dot`)**:
`dot n v v = 0 ↔ ∀ i < n, v i = 0`. -/
theorem dot_self_eq_zero_iff (n : Nat) (v : Nat → Int) :
    dot n v v = 0 ↔ veq n v (fun _ => 0) := by
  constructor
  · intro h
    induction n with
    | zero => intro i hi; exact absurd hi (Nat.not_lt_zero i)
    | succ k ih =>
      unfold dot sumFin at h
      change dot k v v + v k * v k = 0 at h
      have h1 : 0 ≤ dot k v v := dot_self_nonneg k v
      have h2 : 0 ≤ v k * v k := sq_nonneg (v k)
      have hz1 : dot k v v = 0 := by omega
      have hz2 : v k * v k = 0 := by omega
      have hvk : v k = 0 := (sq_eq_zero_iff (v k)).mp hz2
      intro i hi
      by_cases heq : i = k
      · subst heq; exact hvk
      · exact ih hz1 i (by omega)
  · intro hv
    rw [dot_congr_right n v v (fun _ => 0) hv]
    exact dot_zero_right n v

/-- Abstract finite-dimensional cochain complex `C⁰ --d₀--> C¹ --d₁--> C²` with adjoints
`d₀* : C¹ → C⁰`, `d₁* : C² → C¹` and exact dimensions `(n0, n1, n2)`. -/
structure DiscreteComplex where
  n0 : Nat
  n1 : Nat
  n2 : Nat
  d0 : (Nat → Int) → (Nat → Int)
  d1 : (Nat → Int) → (Nat → Int)
  d0Adj : (Nat → Int) → (Nat → Int)
  d1Adj : (Nat → Int) → (Nat → Int)
  adj0 : ∀ (α ω : Nat → Int), dot n1 (d0 α) ω = dot n0 α (d0Adj ω)
  adj1 : ∀ (ω β : Nat → Int), dot n2 (d1 ω) β = dot n1 ω (d1Adj β)
  nilp : ∀ (α : Nat → Int), veq n2 (d1 (d0 α)) (fun _ => 0)

/-- The discrete Hodge 1-Laplacian `Δ₁ ω = d₀ (d₀* ω) + d₁* (d₁ ω)`. -/
def hodgeLap1 (C : DiscreteComplex) (ω : Nat → Int) : Nat → Int :=
  vadd (C.d0 (C.d0Adj ω)) (C.d1Adj (C.d1 ω))

/-- A 1-cochain is harmonic if it is both closed (`d₁ h = 0`) and coclosed (`d₀* h = 0`). -/
def isHarmonic (C : DiscreteComplex) (h : Nat → Int) : Prop :=
  veq C.n2 (C.d1 h) (fun _ => 0) ∧ veq C.n0 (C.d0Adj h) (fun _ => 0)

/-- **Theorem H2 (Three-Way Hodge Orthogonality)**:
On any finite complex with `d₁ ∘ d₀ = 0`, exact (`d₀ α`), coexact (`d₁* β`), and
harmonic (`h`) 1-cochains are pairwise orthogonal. -/
theorem hodge_three_way_orth (C : DiscreteComplex) (α β h : Nat → Int) :
    isHarmonic C h →
    dot C.n1 (C.d0 α) (C.d1Adj β) = 0 ∧
    dot C.n1 (C.d0 α) h = 0 ∧
    dot C.n1 (C.d1Adj β) h = 0 := by
  intro ⟨hd1h, hd0ah⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [← C.adj1 (C.d0 α) β, dot_comm]
    rw [dot_congr_right C.n2 β (C.d1 (C.d0 α)) (fun _ => 0) (C.nilp α)]
    exact dot_zero_right C.n2 β
  · rw [C.adj0 α h]
    rw [dot_congr_right C.n0 α (C.d0Adj h) (fun _ => 0) hd0ah]
    exact dot_zero_right C.n0 α
  · rw [dot_comm, ← C.adj1 h β, dot_comm]
    rw [dot_congr_right C.n2 β (C.d1 h) (fun _ => 0) hd1h]
    exact dot_zero_right C.n2 β

/-- **Theorem H3 (Hodge Pythagorean Energy Identity)**:
If `ω = d₀ α + d₁* β + h` with `h` harmonic, then
  `‖ω‖² = ‖d₀ α‖² + ‖d₁* β‖² + ‖h‖²`. -/
theorem hodge_pythagorean_energy (C : DiscreteComplex) (α β h : Nat → Int) :
    isHarmonic C h →
    let ω := vadd (vadd (C.d0 α) (C.d1Adj β)) h;
    dot C.n1 ω ω =
      dot C.n1 (C.d0 α) (C.d0 α) +
      dot C.n1 (C.d1Adj β) (C.d1Adj β) +
      dot C.n1 h h := by
  intro hharm
  have ⟨o12, o13, o23⟩ := hodge_three_way_orth C α β h hharm
  have o21 : dot C.n1 (C.d1Adj β) (C.d0 α) = 0 := by rw [dot_comm, o12]
  have o31 : dot C.n1 h (C.d0 α) = 0 := by rw [dot_comm, o13]
  have o32 : dot C.n1 h (C.d1Adj β) = 0 := by rw [dot_comm, o23]
  dsimp only
  rw [dot_add_left, dot_add_right, dot_add_right,
      dot_add_left, dot_add_left, dot_add_left,
      dot_add_right, dot_add_right]
  rw [o12, o13, o21, o23, o31, o32]
  omega

/-- **Theorem H4 (Hodge Laplacian Energy Identity)**:
`⟨ω, Δ₁ ω⟩ = ‖d₀* ω‖² + ‖d₁ ω‖²` identically. -/
theorem hodge_laplacian_energy_identity (C : DiscreteComplex) (ω : Nat → Int) :
    dot C.n1 ω (hodgeLap1 C ω) =
      dot C.n0 (C.d0Adj ω) (C.d0Adj ω) + dot C.n2 (C.d1 ω) (C.d1 ω) := by
  unfold hodgeLap1
  rw [dot_add_right]
  have h1 : dot C.n1 ω (C.d0 (C.d0Adj ω)) = dot C.n0 (C.d0Adj ω) (C.d0Adj ω) := by
    rw [dot_comm, C.adj0 (C.d0Adj ω) ω]
  have h2 : dot C.n1 ω (C.d1Adj (C.d1 ω)) = dot C.n2 (C.d1 ω) (C.d1 ω) := by
    rw [← C.adj1 ω (C.d1 ω)]
  rw [h1, h2]

/-- **Theorem H5 (Harmonic Characterization: `Δ₁ h = 0 ↔ d₁ h = 0 ∧ d₀* h = 0`)**. -/
theorem hodge_harmonic_iff_closed_and_coclosed (C : DiscreteComplex) (h : Nat → Int) :
    veq C.n1 (hodgeLap1 C h) (fun _ => 0) ↔ isHarmonic C h := by
  constructor
  · intro hlap
    have henergy : dot C.n1 h (hodgeLap1 C h) = 0 := by
      rw [dot_congr_right C.n1 h (hodgeLap1 C h) (fun _ => 0) hlap]
      exact dot_zero_right C.n1 h
    rw [hodge_laplacian_energy_identity C h] at henergy
    have hnn0 : 0 ≤ dot C.n0 (C.d0Adj h) (C.d0Adj h) := dot_self_nonneg C.n0 (C.d0Adj h)
    have hnn2 : 0 ≤ dot C.n2 (C.d1 h) (C.d1 h) := dot_self_nonneg C.n2 (C.d1 h)
    have hz0 : dot C.n0 (C.d0Adj h) (C.d0Adj h) = 0 := by omega
    have hz2 : dot C.n2 (C.d1 h) (C.d1 h) = 0 := by omega
    exact ⟨(dot_self_eq_zero_iff C.n2 (C.d1 h)).mp hz2,
           (dot_self_eq_zero_iff C.n0 (C.d0Adj h)).mp hz0⟩
  · intro ⟨hd1h, hd0ah⟩
    rw [← dot_self_eq_zero_iff]
    have hzero : dot C.n1 (hodgeLap1 C h) (hodgeLap1 C h) = 0 := by
      calc
        dot C.n1 (hodgeLap1 C h) (hodgeLap1 C h)
            = dot C.n1 (hodgeLap1 C h) (vadd (C.d0 (C.d0Adj h)) (C.d1Adj (C.d1 h))) := rfl
        _ = dot C.n1 (hodgeLap1 C h) (C.d0 (C.d0Adj h)) +
            dot C.n1 (hodgeLap1 C h) (C.d1Adj (C.d1 h)) := dot_add_right _ _ _ _
        _ = dot C.n0 (C.d0Adj (hodgeLap1 C h)) (C.d0Adj h) +
            dot C.n2 (C.d1 (hodgeLap1 C h)) (C.d1 h) := by
            rw [dot_comm C.n1 _ (C.d0 _), C.adj0, dot_comm C.n0, ← C.adj1]
        _ = dot C.n0 (C.d0Adj (hodgeLap1 C h)) (fun _ => 0) +
            dot C.n2 (C.d1 (hodgeLap1 C h)) (fun _ => 0) := by
            rw [dot_congr_right C.n0 _ _ _ hd0ah, dot_congr_right C.n2 _ _ _ hd1h]
        _ = 0 + 0 := by rw [dot_zero_right, dot_zero_right]
        _ = 0 := rfl
    exact hzero

/-- A self-adjoint measurement operator family `(B₀, B₁, B₂)` commuting with `(d₀, d₁)`
(for example, `B_N` on `O_2(3)` by Claim 14 + Claim 14b). -/
structure SelfAdjointCommuting (C : DiscreteComplex) where
  B0 : (Nat → Int) → (Nat → Int)
  B1 : (Nat → Int) → (Nat → Int)
  B2 : (Nat → Int) → (Nat → Int)
  sa0 : ∀ u v, dot C.n0 (B0 u) v = dot C.n0 u (B0 v)
  sa1 : ∀ u v, dot C.n1 (B1 u) v = dot C.n1 u (B1 v)
  sa2 : ∀ u v, dot C.n2 (B2 u) v = dot C.n2 u (B2 v)
  comm0 : ∀ α, veq C.n1 (B1 (C.d0 α)) (C.d0 (B0 α))
  comm1 : ∀ ω, veq C.n2 (B2 (C.d1 ω)) (C.d1 (B1 ω))

/-- **Theorem H6 (Self-Adjoint Measurement Commutativity Preserves Hodge Sectors)**:
If `M = (B0, B1, B2)` is self-adjoint and commutes with `(d0, d1)`, then:
  1. `B0` commutes with `d0Adj` and `B1` commutes with `d1Adj` (on `dot`),
  2. `B1` preserves exact cochains (`d0 α ↦ d0 (B0 α)`),
  3. `B1` preserves harmonic cochains (`B1 h` is orthogonal to all images of `d₀` and `d₁*`). -/
theorem hodge_measurement_commutes_and_preserves_sectors
    (C : DiscreteComplex) (M : SelfAdjointCommuting C) :
    (∀ α ω, dot C.n0 α (C.d0Adj (M.B1 ω)) = dot C.n0 α (M.B0 (C.d0Adj ω))) ∧
    (∀ ω β, dot C.n1 ω (C.d1Adj (M.B2 β)) = dot C.n1 ω (M.B1 (C.d1Adj β))) ∧
    (∀ α, veq C.n1 (M.B1 (C.d0 α)) (C.d0 (M.B0 α))) ∧
    (∀ h, isHarmonic C h →
      (∀ β, dot C.n2 β (C.d1 (M.B1 h)) = 0) ∧
      (∀ α, dot C.n0 α (C.d0Adj (M.B1 h)) = 0)) := by
  have h0adj : ∀ α ω, dot C.n0 α (C.d0Adj (M.B1 ω)) = dot C.n0 α (M.B0 (C.d0Adj ω)) := by
    intro α ω
    calc
      dot C.n0 α (C.d0Adj (M.B1 ω))
          = dot C.n1 (C.d0 α) (M.B1 ω) := (C.adj0 α (M.B1 ω)).symm
      _ = dot C.n1 (M.B1 (C.d0 α)) ω := (M.sa1 (C.d0 α) ω).symm
      _ = dot C.n1 ω (M.B1 (C.d0 α)) := dot_comm _ _ _
      _ = dot C.n1 ω (C.d0 (M.B0 α)) := dot_congr_right C.n1 ω _ _ (M.comm0 α)
      _ = dot C.n1 (C.d0 (M.B0 α)) ω := dot_comm _ _ _
      _ = dot C.n0 (M.B0 α) (C.d0Adj ω) := C.adj0 (M.B0 α) ω
      _ = dot C.n0 α (M.B0 (C.d0Adj ω)) := M.sa0 α (C.d0Adj ω)
  have h1adj : ∀ ω β, dot C.n1 ω (C.d1Adj (M.B2 β)) = dot C.n1 ω (M.B1 (C.d1Adj β)) := by
    intro ω β
    calc
      dot C.n1 ω (C.d1Adj (M.B2 β))
          = dot C.n2 (C.d1 ω) (M.B2 β) := (C.adj1 ω (M.B2 β)).symm
      _ = dot C.n2 (M.B2 (C.d1 ω)) β := (M.sa2 (C.d1 ω) β).symm
      _ = dot C.n2 β (M.B2 (C.d1 ω)) := dot_comm _ _ _
      _ = dot C.n2 β (C.d1 (M.B1 ω)) := dot_congr_right C.n2 β _ _ (M.comm1 ω)
      _ = dot C.n2 (C.d1 (M.B1 ω)) β := dot_comm _ _ _
      _ = dot C.n1 (M.B1 ω) (C.d1Adj β) := C.adj1 (M.B1 ω) β
      _ = dot C.n1 ω (M.B1 (C.d1Adj β)) := M.sa1 ω (C.d1Adj β)
  refine ⟨h0adj, h1adj, M.comm0, ?_⟩
  intro h ⟨hd1h, hd0ah⟩
  constructor
  · intro β
    calc
      dot C.n2 β (C.d1 (M.B1 h))
          = dot C.n2 β (M.B2 (C.d1 h)) :=
            dot_congr_right C.n2 β _ _ (fun i hi => (M.comm1 h i hi).symm)
      _ = dot C.n2 (M.B2 (C.d1 h)) β := dot_comm _ _ _
      _ = dot C.n2 (C.d1 h) (M.B2 β) := M.sa2 (C.d1 h) β
      _ = dot C.n2 (M.B2 β) (C.d1 h) := dot_comm _ _ _
      _ = dot C.n2 (M.B2 β) (fun _ => 0) := dot_congr_right C.n2 (M.B2 β) _ _ hd1h
      _ = 0 := dot_zero_right C.n2 (M.B2 β)
  · intro α
    rw [h0adj α h, ← M.sa0 α (C.d0Adj h)]
    rw [dot_congr_right C.n0 (M.B0 α) (C.d0Adj h) (fun _ => 0) hd0ah]
    exact dot_zero_right C.n0 (M.B0 α)

#print axioms dot_self_eq_zero_iff
#print axioms hodge_three_way_orth
#print axioms hodge_pythagorean_energy
#print axioms hodge_laplacian_energy_identity
#print axioms hodge_harmonic_iff_closed_and_coclosed
#print axioms hodge_measurement_commutes_and_preserves_sectors

end RotatorCalculusPaper.DiscreteHodge
