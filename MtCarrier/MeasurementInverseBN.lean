/-
  MeasurementInverseBN.lean — Pure Constructive Spectral & Inverse Theory of B_N on O_2(3)
  =========================================================================================
  Contour 1B: 0 external dependencies (no Mathlib), 0 Classical.choice, 0 sorryAx.

  Formalizes the five-way decomposition of "inverse of the measurement operator B_N"
  where B_N = K^{2N} is the 2N-step convolution on the cuboctahedral shell O_2(3)
  with 1-step symbol K_hat(k) = (cos k_x cos k_y + cos k_y cos k_z + cos k_z cos k_x) / 3:

    1. Exact algebraic inverse B_N^{-1}: does NOT exist (non-trivial kernel ker B_N = ker K).
    2. Adjoint B_N^*: equals B_N itself (symmetric kernel, still smoothing).
    3. Unregularized Moore-Penrose pseudoinverse B_N^+: exact orthogonal split
       P_vis ⊕ P_ker on noiseless data, but amplifies corner-mode noise by 9^N.
    4. Tikhonov/Wiener regularized inverse R_{lambda,N}: uniformly bounded by AM-GM
       (4 * lambda_d * lambda_n * (d*w)^2 <= (lambda_d*w^2 + lambda_n*d^2)^2).
    5. Loss projector Pi_{lambda,N} = I - R_{lambda,N} B_N: exact partition of unity,
       equals 1 on ker K, and increases monotonically as the mode is damped.

  Plus:
    * Semigroup nesting law: B_{N+M} = B_M ∘ B_N.
    * Relative deconvolution ladder: 9^M < 9^{N+M} for all N >= 1.
    * Sublattice degeneracy witness: k = (pi, pi, pi) yields K_hat = +1 on Z^3.
-/

namespace MtCarrier.MeasurementInverseBN

/-! ## 1. Exact Integer Symbol of K and B_N = K^{2N} on O_2(3) -/

/-- Numerator of the 1-step `O_2(3)` Fourier symbol `K_hat(k) = kNum(cx, cy, cz) / 3`. -/
def kNum (cx cy cz : Int) : Int :=
  cx * cy + cy * cz + cz * cx

/-- Integer numerator of the `B_N` Fourier symbol `W_hat_N(k) = s^(2N) / 9^N`. -/
def bnNum (N : Nat) (s : Int) : Int :=
  s ^ (2 * N)

/-- Integer denominator of the `B_N` Fourier symbol: `3^(2N) = 9^N`. -/
def bnDen (N : Nat) : Int :=
  9 ^ N

/-- Helper: `s^(2N) = (s^2)^N`. -/
theorem bnNum_eq_sq_pow (N : Nat) (s : Int) :
    bnNum N s = (s * s) ^ N := by
  unfold bnNum
  rw [Int.pow_mul]
  have hsq : s ^ 2 = s * s := by
    change s ^ (1 + 1) = s * s
    rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
  rw [hsq]

/-- Helper: `s^2 ≥ 0` for all `s : Int`. -/
theorem sq_nonneg_int (s : Int) : 0 ≤ s * s := by
  if h : 0 ≤ s then
    exact Int.mul_nonneg h h
  else
    have hneg : 0 ≤ -s := by omega
    have hmul : 0 ≤ (-s) * (-s) := Int.mul_nonneg hneg hneg
    rw [Int.neg_mul_neg] at hmul
    exact hmul

/-- Helper: if `-1 ≤ s ≤ 3` then `0 ≤ s^2 ≤ 9`. -/
theorem sq_bounds_of_interval (s : Int) (hlo : -1 ≤ s) (hhi : s ≤ 3) :
    0 ≤ s * s ∧ s * s ≤ 9 := by
  constructor
  · exact sq_nonneg_int s
  · have h1 : 0 ≤ 3 - s := by omega
    have h2 : 0 ≤ 3 + s := by omega
    have hprod : 0 ≤ (3 - s) * (3 + s) := Int.mul_nonneg h1 h2
    have hexp : (3 - s) * (3 + s) = 9 - s * s := by
      simp [Int.mul_add, Int.sub_mul]
      omega
    omega

/-- **Theorem 1 (Multilinear Bounds of `kNum` on `[-1, 1]^3`)**:
For any integer triple `cx, cy, cz ∈ {-1, 0, 1}` (in particular all vertices of the
Brillouin-zone cosine cube), `-1 ≤ kNum cx cy cz ≤ 3`. -/
theorem kNum_bounds_discrete (cx cy cz : Int)
    (hx1 : -1 ≤ cx) (hx2 : cx ≤ 1)
    (hy1 : -1 ≤ cy) (hy2 : cy ≤ 1)
    (hz1 : -1 ≤ cz) (hz2 : cz ≤ 1) :
    -1 ≤ kNum cx cy cz ∧ kNum cx cy cz ≤ 3 := by
  unfold kNum
  have hx : cx = -1 ∨ cx = 0 ∨ cx = 1 := by omega
  have hy : cy = -1 ∨ cy = 0 ∨ cy = 1 := by omega
  have hz : cz = -1 ∨ cz = 0 ∨ cz = 1 := by omega
  rcases hx with rfl | rfl | rfl <;>
  rcases hy with rfl | rfl | rfl <;>
  rcases hz with rfl | rfl | rfl <;>
  decide

/-- **Theorem 2 (Non-negative Contraction of `B_N`)**:
For any `N : Nat` and any `-1 ≤ s ≤ 3`, `0 ≤ bnNum N s ≤ bnDen N` (i.e., `W_hat_N ∈ [0, 1]`).
Why `2N` steps: squaring makes the symbol non-negative on all of `[-1/3, 1]`. -/
theorem bn_psd_contraction (N : Nat) (s : Int) (hlo : -1 ≤ s) (hhi : s ≤ 3) :
    0 ≤ bnNum N s ∧ bnNum N s ≤ bnDen N := by
  rw [bnNum_eq_sq_pow]
  unfold bnDen
  have ⟨hs0, hs9⟩ := sq_bounds_of_interval s hlo hhi
  induction N with
  | zero => rw [Int.pow_zero, Int.pow_zero]; exact ⟨by decide, by decide⟩
  | succ k ih =>
    rw [Int.pow_succ, Int.pow_succ]
    constructor
    · exact Int.mul_nonneg ih.1 hs0
    · have h1 : (s * s) ^ k * (s * s) ≤ (9 : Int) ^ k * (s * s) :=
        Int.mul_le_mul_of_nonneg_right ih.2 hs0
      have h9k : (0 : Int) ≤ (9 : Int) ^ k := Int.le_trans ih.1 ih.2
      have h2 : (9 : Int) ^ k * (s * s) ≤ (9 : Int) ^ k * 9 :=
        Int.mul_le_mul_of_nonneg_left hs9 h9k
      exact Int.le_trans h1 h2

/-- **Theorem 2b (Exact Positivity of Denominator `bnDen N = 9^N > 0`)**. -/
theorem bnDen_pos (N : Nat) : 0 < bnDen N := by
  unfold bnDen
  induction N with
  | zero => decide
  | succ k ih =>
    rw [Int.pow_succ]
    exact Int.mul_pos ih (by decide)

/-! ## 2. Exact Semigroup Law and Kernel Invariance (`ker B_N = ker K`) -/

/-- **Theorem 3 (Exact Semigroup / Nesting Law `B_{N+M} = B_M ∘ B_N`)**. -/
theorem bn_semigroup (N M : Nat) (s : Int) :
    bnNum (N + M) s = bnNum N s * bnNum M s ∧
    bnDen (N + M) = bnDen N * bnDen M := by
  constructor
  · unfold bnNum
    rw [Nat.mul_add, Int.pow_add]
  · unfold bnDen
    rw [Int.pow_add]

/-- Helper: in `Int`, `a^n = 0 ↔ a = 0` for `n ≥ 1`. -/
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
        · subst hk
          simp [Int.pow_zero] at h1
        · exact ih (by omega) h1
      · exact h2
  · intro ha
    subst ha
    cases n with
    | zero => omega
    | succ k => simp [Int.pow_succ]

/-- **Theorem 4 (Kernel Invariance: `ker B_N = ker K` for all `N ≥ 1`)**:
The exact blind spot of `B_N` does NOT grow with `N`; it is already fixed at `N = 1`.
Higher `N` only suppresses non-zero short-wavelength modes exponentially. -/
theorem bn_kernel_invariance (N : Nat) (hN : 1 ≤ N) (s : Int) :
    bnNum N s = 0 ↔ s = 0 := by
  unfold bnNum
  exact int_pow_eq_zero_iff s (2 * N) (by omega)

/-- **Theorem 5 (Non-Existence of Exact Inverse `B_N^{-1}` — Nodal Line Witness)**:
Along the entire line `k = (pi/2, pi/2, k_z)` (`cx = 0, cy = 0`, any `cz`),
`kNum 0 0 cz = 0`, so `B_N` annihilates the mode identically at every `N ≥ 1`. -/
theorem bn_nodal_line_annihilated (N : Nat) (hN : 1 ≤ N) (cz : Int) :
    kNum 0 0 cz = 0 ∧ bnNum N (kNum 0 0 cz) = 0 := by
  have hk : kNum 0 0 cz = 0 := by
    unfold kNum
    simp
  exact ⟨hk, (bn_kernel_invariance N hN _).mpr hk⟩

/-- **Theorem 5b (Sublattice Degeneracy Witness on `Z^3`)**:
The checkerboard mode `k = (pi, pi, pi)` (`cx = cy = cz = -1`) satisfies `kNum = 3`
and `bnNum N 3 = bnDen N`, matching `k = (0, 0, 0)` because `O_2(3)` preserves `x+y+z mod 2`. -/
theorem bn_checkerboard_sublattice_invariant (N : Nat) :
    kNum (-1) (-1) (-1) = kNum 1 1 1 ∧ bnNum N (kNum (-1) (-1) (-1)) = bnDen N := by
  have hk : kNum (-1) (-1) (-1) = 3 := by decide
  have h1 : kNum 1 1 1 = 3 := by decide
  constructor
  · omega
  · rw [hk, bnNum_eq_sq_pow]
    unfold bnDen
    simp

/-! ## 3. Self-Adjointness (`B_N^* = B_N`) and Orthogonal Moore-Penrose Split -/

/-- Finite spectral inner product `⟨f, g⟩ = ∑_i f_i * g_i`. -/
def dotList : List (Int × Int) → Int
  | [] => 0
  | (f, g) :: rest => f * g + dotList rest

/-- Spectral action of a diagonal symmetric multiplier `w` on the left argument of `⟨B f, g⟩`. -/
def dotMulLeft : List (Int × Int × Int) → Int
  | [] => 0
  | (w, f, g) :: rest => (w * f) * g + dotMulLeft rest

/-- Spectral action of a diagonal symmetric multiplier `w` on the right argument of `⟨f, B g⟩`. -/
def dotMulRight : List (Int × Int × Int) → Int
  | [] => 0
  | (w, f, g) :: rest => f * (w * g) + dotMulRight rest

/-- **Theorem 6 (Self-Adjointness `B_N^* = B_N`)**:
Because `W_N(-z) = W_N(z)`, its Fourier symbol is real and diagonal, so
`⟨B_N f, g⟩ = ⟨f, B_N g⟩` identically. Thus `B_N^*` is another smoothing pass, not an inverse. -/
theorem bn_self_adjoint (modes : List (Int × Int × Int)) :
    dotMulLeft modes = dotMulRight modes := by
  induction modes with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨w, f, g⟩
    dsimp [dotMulLeft, dotMulRight]
    have hcomm : (w * f) * g = f * (w * g) := by
      rw [Int.mul_assoc, Int.mul_left_comm w f g]
    rw [hcomm, ih]

/-- Parseval energy of the visible component (`s ≠ 0`) across a list of `(s, amp)` modes. -/
def visibleEnergy : List (Int × Int) → Int
  | [] => 0
  | (s, a) :: rest => (if s = 0 then 0 else a * a) + visibleEnergy rest

/-- Parseval energy of the kernel component (`s = 0`) across a list of `(s, amp)` modes. -/
def kernelEnergy : List (Int × Int) → Int
  | [] => 0
  | (s, a) :: rest => (if s = 0 then a * a else 0) + kernelEnergy rest

/-- Total Parseval energy across a list of `(s, amp)` modes. -/
def totalEnergy : List (Int × Int) → Int
  | [] => 0
  | (_, a) :: rest => a * a + totalEnergy rest

/-- **Theorem 7 (Exact Moore-Penrose Orthogonal Energy Split `‖P_vis F‖² + ‖P_ker F‖² = ‖F‖²`)**:
On noiseless data, the orthogonal decomposition `F = P_vis F ⊕ P_ker F` induced by `B_N^+ B_N`
and `I - B_N^+ B_N` conserves energy identically. -/
theorem bn_moore_penrose_energy_split (modes : List (Int × Int)) :
    visibleEnergy modes + kernelEnergy modes = totalEnergy modes := by
  induction modes with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨s, a⟩
    dsimp [visibleEnergy, kernelEnergy, totalEnergy]
    by_cases hs : s = 0
    · simp [hs]; omega
    · simp [hs]; omega

/-! ## 4. Unregularized Noise Amplification (`9^N`) vs Relative Ladder (`9^M`) -/

/-- **Theorem 8 (Exact Corner-Mode Amplification Factor `9^N`)**:
At the Brillouin-zone corner `k = (pi, 0, 0)` (`cx = -1, cy = 1, cz = 1`),
`kNum = -1`, so `bnNum N (-1) = 1` and `bnDen N = 9^N`.
Therefore unregularized `B_N^+` multiplies any perturbation on this mode by `9^N`. -/
theorem bn_corner_amplification_exact (N : Nat) :
    kNum (-1) 1 1 = -1 ∧ bnNum N (kNum (-1) 1 1) = 1 ∧ bnDen N = 9 ^ N := by
  have hk : kNum (-1) 1 1 = -1 := by decide
  refine ⟨hk, ?_, rfl⟩
  rw [hk, bnNum_eq_sq_pow]
  change (1 : Int) ^ N = 1
  exact Int.one_pow

/-- Helper: `1 < 9^N` for all `N ≥ 1`. -/
theorem one_lt_nine_pow (N : Nat) (hN : 1 ≤ N) : (1 : Int) < 9 ^ N := by
  induction N with
  | zero => omega
  | succ k ih =>
    rw [Int.pow_succ]
    by_cases hk : k = 0
    · subst hk; decide
    · have h := ih (by omega)
      omega

/-- **Theorem 9 (Relative Deconvolution Ladder: `9^M < 9^{N+M}` for `N ≥ 1`)**:
Stepping from a coarser instrument `B_{N+M}` back to a finer instrument `B_N` only inverts
`B_M` (by the semigroup law `B_{N+M} = B_M ∘ B_N`), whose corner amplification `9^M` is
strictly smaller than full inversion `9^{N+M}` to the micro-lattice `M`. -/
theorem bn_relative_deconvolution_strictly_easier (N M : Nat) (hN : 1 ≤ N) :
    bnDen M < bnDen (N + M) := by
  have hsemi := (bn_semigroup N M 1).2
  rw [hsemi]
  have h1 : (1 : Int) < bnDen N := one_lt_nine_pow N hN
  have hM : 0 < bnDen M := bnDen_pos M
  have hstep : 1 * bnDen M < bnDen N * bnDen M :=
    Int.mul_lt_mul_of_pos_right h1 hM
  simpa using hstep

/-! ## 5. Tikhonov / Wiener Regularized Inverse `R_{λ,N}` and Loss Projector `Π_{λ,N}` -/

/-- Cleared-denominator Tikhonov regularized inverse numerator:
`R(w, d, λ_n, λ_d) = (λ_d * d * w) / (λ_d * w^2 + λ_n * d^2)`. -/
def tikhonovNum (w d lamD : Int) : Int :=
  lamD * d * w

/-- Cleared-denominator Tikhonov denominator: `λ_d * w^2 + λ_n * d^2`. -/
def tikhonovDen (w d lamN lamD : Int) : Int :=
  lamD * (w * w) + lamN * (d * d)

/-- Cleared-denominator loss projector numerator:
`Π(w, d, λ_n, λ_d) = (λ_n * d^2) / (λ_d * w^2 + λ_n * d^2)`. -/
def lossNum (d lamN : Int) : Int :=
  lamN * (d * d)

/-- Cleared-denominator resolved (visible) fraction numerator:
`R * (w/d) = (λ_d * w^2) / (λ_d * w^2 + λ_n * d^2)`. -/
def resolvedNum (w lamD : Int) : Int :=
  lamD * (w * w)

/-- **Theorem 10 (Exact Partition of Unity: `R_{λ,N} * (w/d) + Π_{λ,N} = 1`)**:
With zero approximation and zero division, the Tikhonov resolved share and the loss projector
sum to the exact denominator, and on kernel modes (`w = 0`) we get `R = 0` and `Π = 1`. -/
theorem tikhonov_partition_and_kernel
    (w d lamN lamD : Int) (hd : 0 < d) (hlamN : 0 < lamN) (hlamD : 0 < lamD) :
    0 < tikhonovDen w d lamN lamD ∧
    resolvedNum w lamD + lossNum d lamN = tikhonovDen w d lamN lamD ∧
    tikhonovNum 0 d lamD = 0 ∧
    lossNum d lamN = tikhonovDen 0 d lamN lamD := by
  have hd2 : 0 < d * d := Int.mul_pos hd hd
  have hw2 : 0 ≤ w * w := sq_nonneg_int w
  have hterm1 : 0 ≤ lamD * (w * w) := Int.mul_nonneg (by omega) hw2
  have hterm2 : 0 < lamN * (d * d) := Int.mul_pos hlamN hd2
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold tikhonovDen; omega
  · unfold resolvedNum lossNum tikhonovDen; rfl
  · unfold tikhonovNum; simp
  · unfold lossNum tikhonovDen; simp

/-- **Theorem 11 (Uniform AM-GM Stability Bound for Regularized `R_{λ,N}`)**:
For ALL `w, d, λ_n, λ_d ≥ 0` (independent of `N` and even near `w = 0`),
`4 * λ_n * (λ_d * d * w)^2 ≤ λ_d * (λ_d * w^2 + λ_n * d^2)^2`,
i.e., `|R_{λ,N}| ≤ 1 / (2 √λ)` uniformly without blow-up! -/
theorem tikhonov_uniform_stability_amgm (w d lamN lamD : Int) :
    4 * (lamD * (w * w)) * (lamN * (d * d)) ≤
    tikhonovDen w d lamN lamD * tikhonovDen w d lamN lamD := by
  unfold tikhonovDen
  let A : Int := lamD * (w * w)
  let B : Int := lamN * (d * d)
  change 4 * A * B ≤ (A + B) * (A + B)
  have hsq : 0 ≤ (A - B) * (A - B) := sq_nonneg_int (A - B)
  have hid : (A + B) * (A + B) - 4 * A * B = (A - B) * (A - B) := by
    simp [Int.mul_add, Int.add_mul, Int.sub_mul, Int.mul_sub]
    have hcomm : A * B = B * A := Int.mul_comm A B
    rw [hcomm, Int.mul_assoc 4 A B, hcomm]
    omega
  omega

/-- **Theorem 12 (Monotonicity of Blind-Spot Loss Under Damping)**:
If a mode is damped further (`0 ≤ w₁ ≤ w₂`), then the Tikhonov loss fraction satisfies
`Π(w₂) ≤ Π(w₁)` (exact cross-multiplied inequality: `lossNum * den(w₁) ≤ lossNum * den(w₂)`).
Thus increasing the aperture `N` monotonically moves energy into the loss channel `Π_{λ,N}`. -/
theorem tikhonov_loss_monotone_in_damping
    (w1 w2 d lamN lamD : Int)
    (hw1 : 0 ≤ w1) (hle : w1 ≤ w2) (hlamN : 0 ≤ lamN) (hlamD : 0 ≤ lamD) :
    lossNum d lamN * tikhonovDen w1 d lamN lamD ≤
    lossNum d lamN * tikhonovDen w2 d lamN lamD := by
  have hw_sq : w1 * w1 ≤ w2 * w2 := by
    have h1 : w1 * w1 ≤ w2 * w1 := Int.mul_le_mul_of_nonneg_right hle hw1
    have h2 : w2 * w1 ≤ w2 * w2 := Int.mul_le_mul_of_nonneg_left hle (Int.le_trans hw1 hle)
    exact Int.le_trans h1 h2
  have hden : tikhonovDen w1 d lamN lamD ≤ tikhonovDen w2 d lamN lamD := by
    unfold tikhonovDen
    have hmul : lamD * (w1 * w1) ≤ lamD * (w2 * w2) :=
      Int.mul_le_mul_of_nonneg_left hw_sq hlamD
    omega
  have hloss : 0 ≤ lossNum d lamN := by
    unfold lossNum
    exact Int.mul_nonneg hlamN (sq_nonneg_int d)
  exact Int.mul_le_mul_of_nonneg_left hden hloss

-- Axiom audit — pure constructive contour check (`propext`, `Quot.sound` only).
#print axioms bn_psd_contraction
#print axioms bn_semigroup
#print axioms bn_kernel_invariance
#print axioms bn_nodal_line_annihilated
#print axioms bn_checkerboard_sublattice_invariant
#print axioms bn_self_adjoint
#print axioms bn_moore_penrose_energy_split
#print axioms bn_corner_amplification_exact
#print axioms bn_relative_deconvolution_strictly_easier
#print axioms tikhonov_partition_and_kernel
#print axioms tikhonov_uniform_stability_amgm
#print axioms tikhonov_loss_monotone_in_damping

end MtCarrier.MeasurementInverseBN
