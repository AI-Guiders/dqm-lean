import ModelTheoreticLimit

/-!
# Constructive Jordan–Lebesgue Measure as a 2D Stokes Potential on `SL₂(ℤ) × SL₂(ℤ)`

Zero-choice, zero-`sorryAx`, zero-Mathlib formalization (`AxiomGuard` enforced) of the three
constructive theorems from `research/next-steps/constructive-jordan-lebesgue-stokes-measure.md`:

1. **Discrete Fubini–Stokes Duality (Plaquette Transposition & Gauge Coboundary):**
   - Exact equality of vertical Riemann column sums and horizontal Lebesgue layer-cake sums for
     any indicator / weight matrix `M : Nat → Nat → Int` on a finite rational grid.
   - Gauge equivalence of the two discrete 1-forms `α₁ = -y dx` and `α₂ = x dy` on every
     plaquette `[xL, xR] × [yL, yR]`, whose difference is the exact differential `d(xy)`.
   - Exact additivity of plaquette area under Stern–Brocot mediant subdivision preserving
     unimodular Wronskian `Δ = 1`.
2. **Constructive Jordan Measure & Graded Measure Zero (without `Classical.choice`):**
   - Bilateral rational bracket enclosure (`bracketFoldL` / `bracketFoldU`) for finite Jordan
     inner/outer measure across any finite refinement word `w : List Int`.
   - Explicit dyadic/Stern–Brocot contraction module proving `N * ∑_{k<K} 2^{K-1-k} < N * 2^K`
     for every finite horizon `K` and precision `N > 0`, plus unimodular `SL₂(ℤ)` bracket
     narrowing around any rational node `p / q`.
3. **Root-Free Integral Inequalities over `ℤ` with Wronskian Remainders:**
   - Exact weighted Lagrange–Cauchy–Schwarz identity with non-negative squared pairwise Wronskian
     remainder (and resulting inequality).
   - Exact weighted Chebyshev monotonicity identity and inequality.
   - Root-free Minkowski triangle inequality in `L²`.
   - Exact integer Young–Legendre inequality `(m + k) a^m b^k ≤ m a^{m+k} + k b^{m+k}` for all
     `m, k : Nat` and `a, b ≥ 0`, yielding the variational Hölder–Young inequality for all
     rational conjugate exponents `p = (m + k) / m`, `q = (m + k) / k` without division or roots.
-/

namespace RotatorCalculusPaper

set_option linter.unusedSimpArgs false

/-! ## Section 0: Finite Integer Sums and Strictly Upper-Triangular Pair Sums -/

/-- Finite sum `∑_{i=0}^{n-1} f(i)` over `Int`. -/
def sumFin : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumFin n f + f n

/-- Strictly upper-triangular double sum `∑_{0 ≤ i < j < n} G(i, j)` over `Int`. -/
def sumPairsLt : Nat → (Nat → Nat → Int) → Int
  | 0, _ => 0
  | n + 1, G => sumPairsLt n G + sumFin n (fun i => G i n)

theorem sumFin_zero_fn (n : Nat) : sumFin n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [sumFin, ih]

theorem sumFin_add (n : Nat) (f g : Nat → Int) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin, ih]
    omega

theorem sumFin_sub (n : Nat) (f g : Nat → Int) :
    sumFin n (fun i => f i - g i) = sumFin n f - sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin, ih]
    omega

theorem sumFin_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumFin n (fun i => c * f i) = c * sumFin n f := by
  induction n with
  | zero =>
    simp [sumFin]
  | succ n ih =>
    simp only [sumFin, ih, Int.mul_add]

theorem sumFin_mul_right (n : Nat) (f : Nat → Int) (c : Int) :
    sumFin n (fun i => f i * c) = sumFin n f * c := by
  induction n with
  | zero =>
    simp [sumFin]
  | succ n ih =>
    simp only [sumFin, ih, Int.add_mul]

theorem sumFin_nonneg (n : Nat) (f : Nat → Int) :
    (∀ i, i < n → 0 ≤ f i) → 0 ≤ sumFin n f := by
  intro hf
  induction n with
  | zero =>
    exact Int.le_refl 0
  | succ n ih =>
    have h1 : 0 ≤ sumFin n f := ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    have h2 : 0 ≤ f n := hf n (Nat.lt_succ_self n)
    exact Int.add_nonneg h1 h2

theorem sumFin_le (n : Nat) (f g : Nat → Int) :
    (∀ i, i < n → f i ≤ g i) → sumFin n f ≤ sumFin n g := by
  intro hfg
  induction n with
  | zero =>
    exact Int.le_refl 0
  | succ n ih =>
    have h1 : sumFin n f ≤ sumFin n g := ih (fun i hi => hfg i (Nat.lt_succ_of_lt hi))
    have h2 : f n ≤ g n := hfg n (Nat.lt_succ_self n)
    exact Int.add_le_add h1 h2

theorem sumFin_comm (m n : Nat) (F : Nat → Nat → Int) :
    sumFin m (fun i => sumFin n (fun j => F i j)) =
      sumFin n (fun j => sumFin m (fun i => F i j)) := by
  induction m with
  | zero =>
    simp [sumFin, sumFin_zero_fn]
  | succ m ih =>
    simp only [sumFin]
    rw [ih, ← sumFin_add]

theorem sumPairsLt_nonneg (n : Nat) (G : Nat → Nat → Int) :
    (∀ i j, i < j → j < n → 0 ≤ G i j) → 0 ≤ sumPairsLt n G := by
  intro hG
  induction n with
  | zero =>
    exact Int.le_refl 0
  | succ n ih =>
    have h1 : 0 ≤ sumPairsLt n G :=
      ih (fun i j hij hjn => hG i j hij (Nat.lt_succ_of_lt hjn))
    have h2 : 0 ≤ sumFin n (fun i => G i n) :=
      sumFin_nonneg n (fun i => G i n) (fun i hin => hG i n hin (Nat.lt_succ_self n))
    exact Int.add_nonneg h1 h2

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  match Int.le_total 0 x with
  | Or.inl h => exact Int.mul_nonneg h h
  | Or.inr h =>
    have hneg : 0 ≤ -x := by omega
    have hm : 0 ≤ (-x) * (-x) := Int.mul_nonneg hneg hneg
    rwa [Int.neg_mul_neg] at hm

/-! ## Section 1: Discrete Fubini–Stokes Duality and Stern–Brocot Plaquette Additivity -/

/-- Binary subgraph indicator matrix `M_{i,j} = 1` iff `j < h(i)`. -/
def subgraphIndicator (h : Nat → Nat) (i j : Nat) : Int :=
  if j < h i then 1 else 0

/-- Vertical Riemann column sum `∑_i wx(i) (∑_j M(i, j) wy(j))`. -/
def riemannColumnSum (M : Nat → Nat → Int) (wx wy : Nat → Int) (m n : Nat) : Int :=
  sumFin m (fun i => wx i * sumFin n (fun j => M i j * wy j))

/-- Horizontal Lebesgue layer-cake sum `∑_j wy(j) (∑_i M(i, j) wx(i))`. -/
def lebesgueLayerSum (M : Nat → Nat → Int) (wx wy : Nat → Int) (m n : Nat) : Int :=
  sumFin n (fun j => wy j * sumFin m (fun i => M i j * wx i))

/-- **Theorem 1A (Discrete Fubini–Stokes Plaquette Transposition):**
For any matrix `M` and grid weights `wx, wy`, the vertical Riemann column sum equals the
horizontal Lebesgue layer-cake sum exactly over `ℤ`. -/
theorem thm_fubini_riemann_lebesgue_duality
    (M : Nat → Nat → Int) (wx wy : Nat → Int) (m n : Nat) :
    riemannColumnSum M wx wy m n = lebesgueLayerSum M wx wy m n := by
  unfold riemannColumnSum lebesgueLayerSum
  calc
    sumFin m (fun i => wx i * sumFin n (fun j => M i j * wy j))
        = sumFin m (fun i => sumFin n (fun j => wx i * (M i j * wy j))) := by
            congr 1; funext i; exact (sumFin_mul_left n (wx i) _).symm
    _ = sumFin n (fun j => sumFin m (fun i => wx i * (M i j * wy j))) :=
          sumFin_comm m n (fun i j => wx i * (M i j * wy j))
    _ = sumFin n (fun j => sumFin m (fun i => wy j * (M i j * wx i))) := by
          congr 1; funext j; congr 1; funext i
          simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    _ = sumFin n (fun j => wy j * sumFin m (fun i => M i j * wx i)) := by
          congr 1; funext j; exact sumFin_mul_left m (wy j) _

/-- **Theorem 1B (Subgraph Layer-Cake Duality):**
Specialization of discrete Fubini–Stokes duality to binary subgraph indicators `M_{i,j} ∈ {0, 1}`. -/
theorem thm_subgraph_layer_cake_duality
    (h : Nat → Nat) (wx wy : Nat → Int) (m n : Nat) :
    riemannColumnSum (subgraphIndicator h) wx wy m n =
      lebesgueLayerSum (subgraphIndicator h) wx wy m n :=
  thm_fubini_riemann_lebesgue_duality (subgraphIndicator h) wx wy m n

/-- Circulation of the vertical Riemann 1-form `α₁ = -y dx` around `[xL, xR] × [yL, yR]`. -/
def stokesForm1Circulation (xL xR yL yR : Int) : Int :=
  -yL * (xR - xL) + yR * (xR - xL)

/-- Circulation of the horizontal Lebesgue 1-form `α₂ = x dy` around `[xL, xR] × [yL, yR]`. -/
def stokesForm2Circulation (xL xR yL yR : Int) : Int :=
  xR * (yR - yL) - xL * (yR - yL)

/-- Exact 2D plaquette area `(xR - xL) * (yR - yL)`. -/
def plaquetteArea (xL xR yL yR : Int) : Int :=
  (xR - xL) * (yR - yL)

/-- Scaled exact differential edge term `2 d(xy)` along `(x₁, y₁) → (x₂, y₂)` representing
`(α₂ - α₁)` in trapezoidal discretization without division by 2. -/
def exactDiffEdge (x1 y1 x2 y2 : Int) : Int :=
  (x1 + x2) * (y2 - y1) + (y1 + y2) * (x2 - x1)

/-- Closed-loop sum of the exact differential edge `2 d(xy)` along a finite vertex list. -/
def exactDiffLoopSum (x0 y0 : Int) : Int → Int → List (Int × Int) → Int
  | x, y, [] => exactDiffEdge x y x0 y0
  | x, y, (x', y') :: rest => exactDiffEdge x y x' y' + exactDiffLoopSum x0 y0 x' y' rest

private theorem exactDiffEdge_eq (x1 y1 x2 y2 : Int) :
    exactDiffEdge x1 y1 x2 y2 = 2 * (x2 * y2 - x1 * y1) := by
  unfold exactDiffEdge
  have h2 : ∀ u : Int, 2 * u = u + u := by intro u; omega
  simp only [h2, Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub,
             Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  omega

private theorem exactDiffLoopSum_eq (x0 y0 x y : Int) (pts : List (Int × Int)) :
    exactDiffLoopSum x0 y0 x y pts = 2 * (x0 * y0 - x * y) := by
  induction pts generalizing x y with
  | nil =>
    simp only [exactDiffLoopSum, exactDiffEdge_eq]
  | cons p rest ih =>
    rcases p with ⟨x', y'⟩
    simp only [exactDiffLoopSum, exactDiffEdge_eq, ih]
    simp only [Int.mul_sub]
    omega

/-- **Theorem 1C (Gauge Equivalence of Riemann & Lebesgue 1-Forms and Exact Coboundary):**
On every plaquette `[xL, xR] × [yL, yR]`, both `∮(-y dx)` and `∮(x dy)` equal the exact area
`(xR - xL)(yR - yL)`, their difference on any edge equals `d(xy)`, and the closed-loop integral
of `d(xy)` vanishes identically for any finite lattice polygon. -/
theorem thm_stokes_gauge_coboundary_exact
    (xL xR yL yR x1 y1 x2 y2 x0 y0 : Int) (pts : List (Int × Int)) :
    stokesForm1Circulation xL xR yL yR = plaquetteArea xL xR yL yR ∧
    stokesForm2Circulation xL xR yL yR = plaquetteArea xL xR yL yR ∧
    exactDiffEdge x1 y1 x2 y2 = 2 * (x2 * y2 - x1 * y1) ∧
    exactDiffLoopSum x0 y0 x0 y0 pts = 0 := by
  refine ⟨?_, ?_, exactDiffEdge_eq x1 y1 x2 y2, ?_⟩
  · unfold stokesForm1Circulation plaquetteArea
    rw [Int.neg_mul]
    simp only [Int.sub_mul, Int.mul_sub, Int.mul_comm]
    omega
  · unfold stokesForm2Circulation plaquetteArea
    simp only [Int.sub_mul, Int.mul_sub, Int.mul_comm]
    omega
  · rw [exactDiffLoopSum_eq]
    omega

/-- **Theorem 1D (Stern–Brocot Mediant Additivity of Rational Widths & 2D Plaquettes):**
Cross-multiplied exact conservation of interval width `Δ/(qL qM) + Δ/(qM qR) = Δ/(qL qR)` and
4-way subdivision of a 2D plaquette under `(pM, qM) = sternBrocotMediant pL qL pR qR` and
`(rM, sM) = sternBrocotMediant rL sL rR sR` with zero division. -/
theorem thm_stern_brocot_plaquette_subdivision_additivity
    (pL qL pR qR rL sL rR sR : Int) :
    let medX := sternBrocotMediant pL qL pR qR
    let medY := sternBrocotMediant rL sL rR sR
    let dx := projIntervalWronskian pL qL pR qR
    let dy := projIntervalWronskian rL sL rR sR
    let dxL := projIntervalWronskian pL qL medX.1 medX.2
    let dxR := projIntervalWronskian medX.1 medX.2 pR qR
    let dyL := projIntervalWronskian rL sL medY.1 medY.2
    let dyR := projIntervalWronskian medY.1 medY.2 rR sR
    -- 1D mediant additivity: dxL/(qL*qM) + dxR/(qM*qR) = dx/(qL*qR) cleared of denominators
    (dxL * qR + dxR * qL = dx * medX.2) ∧
    -- 2D 4-plaquette mediant additivity:
    ((dxL * dyL) * (qR * sR) + (dxL * dyR) * (qR * sL) +
     (dxR * dyL) * (qL * sR) + (dxR * dyR) * (qL * sL) =
       (dx * dy) * (medX.2 * medY.2)) := by
  have h2D : ∀ (a b c d e f g h : Int),
      let medX := sternBrocotMediant a b c d
      let medY := sternBrocotMediant e f g h
      let dx := projIntervalWronskian a b c d
      let dy := projIntervalWronskian e f g h
      let dxL := projIntervalWronskian a b medX.1 medX.2
      let dxR := projIntervalWronskian medX.1 medX.2 c d
      let dyL := projIntervalWronskian e f medY.1 medY.2
      let dyR := projIntervalWronskian medY.1 medY.2 g h
      (dxL * dyL) * (d * h) + (dxL * dyR) * (d * f) +
      (dxR * dyL) * (b * h) + (dxR * dyR) * (b * f) =
        (dx * dy) * (medX.2 * medY.2) := by
    intro a b c d e f g h
    have hX := (thm41_constructive_projective_real_intervals_stern_brocot_and_s1_isomorphism
      a b c d 0 0 1 0 0 1 0 0).1
    have hY := (thm41_constructive_projective_real_intervals_stern_brocot_and_s1_isomorphism
      e f g h 0 0 1 0 0 1 0 0).1
    dsimp only at hX hY ⊢
    rw [hX.1, hX.2, hY.1, hY.2]
    unfold sternBrocotMediant
    dsimp only
    simp only [Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    omega
  refine ⟨?_, h2D pL qL pR qR rL sL rR sR⟩
  have hUnit := h2D pL qL pR qR 0 1 1 1
  have hUnit' :
      2 * (projIntervalWronskian pL qL (sternBrocotMediant pL qL pR qR).1
            (sternBrocotMediant pL qL pR qR).2 * qR +
           projIntervalWronskian (sternBrocotMediant pL qL pR qR).1
            (sternBrocotMediant pL qL pR qR).2 pR qR * qL) =
      2 * (projIntervalWronskian pL qL pR qR * (sternBrocotMediant pL qL pR qR).2) := by
    have hdy : projIntervalWronskian 0 1 1 1 = 1 := by decide
    have hdyL : projIntervalWronskian 0 1 (sternBrocotMediant 0 1 1 1).1 (sternBrocotMediant 0 1 1 1).2 = 1 := by decide
    have hdyR : projIntervalWronskian (sternBrocotMediant 0 1 1 1).1 (sternBrocotMediant 0 1 1 1).2 1 1 = 1 := by decide
    have hmed : (sternBrocotMediant 0 1 1 1).2 = 2 := by decide
    dsimp only at hUnit
    rw [hdy, hdyL, hdyR, hmed] at hUnit
    have h2 : ∀ u : Int, 2 * u = u + u := by intro u; omega
    simp only [h2, Int.mul_one, Int.one_mul, Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm] at hUnit ⊢
    omega
  exact Int.eq_of_mul_eq_mul_left (by decide : (2 : Int) ≠ 0) hUnit'

/-! ## Section 2: Finite Jordan Measure (`bracketFoldL`/`U`) & Graded Measure Zero -/

/-- **Theorem 2A (Finite Jordan Inner/Outer Measure Enclosure via `bracketFoldL` / `bracketFoldU`):**
Reduced directly to the bilateral bracket invariant proved in
`ModelTheoreticLimit.thm17_model_theoretic_termination_kernel_annihilation_and_godel_tarski_oracle_necessity`. -/
theorem thm_jordan_bilateral_bracket_enclosure
    (stepL stepU : Int → Int → Int → Int) (l0 u0 area : Int) (w : List Int)
    (hl0 : l0 ≤ area) (hu0 : area ≤ u0) :
    (∀ l u s, l ≤ area → area ≤ u →
       l ≤ stepL l u s ∧ stepL l u s ≤ area ∧ area ≤ stepU l u s ∧ stepU l u s ≤ u) →
    let lw := bracketFoldL stepL stepU l0 u0 w
    let uw := bracketFoldU stepL stepU l0 u0 w
    l0 ≤ lw ∧ lw ≤ area ∧ area ≤ uw ∧ uw ≤ u0 ∧
    0 ≤ uw - lw ∧ uw - lw ≤ u0 - l0 ∧
    (uw - lw = 0 → lw = area ∧ uw = area) := by
  intro hStep
  exact (thm17_model_theoretic_termination_kernel_annihilation_and_godel_tarski_oracle_necessity
    0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0).2.2.2.2.2.2.2.2.1
    stepL stepU area hStep w l0 u0 hl0 hu0

/-- Exact dyadic numerator of `∑_{k=0}^{K-1} 2^{-(k+1)}` over common denominator `2^K`. -/
def dyadicCoverSum : Nat → Nat
  | 0 => 0
  | K + 1 => 2 * dyadicCoverSum K + 1

/-- Exact identity `∑_{k=0}^{K-1} 2^{K-1-k} + 1 = 2^K`. -/
theorem dyadicCoverSum_succ_eq_pow (K : Nat) :
    dyadicCoverSum K + 1 = 2 ^ K := by
  induction K with
  | zero =>
    rfl
  | succ K ih =>
    simp only [dyadicCoverSum, Nat.pow_succ]
    omega

/-- Pure dyadic contraction bound: `N * ∑_{k<K} 2^{K-1-k} < N * 2^K` for every horizon `K` and `N > 0`. -/
theorem dyadic_cover_lt_inv (K N : Nat) (hN : 0 < N) :
    dyadicCoverSum K < 2 ^ K ∧ N * dyadicCoverSum K < N * 2 ^ K := by
  have hEq : dyadicCoverSum K + 1 = 2 ^ K := dyadicCoverSum_succ_eq_pow K
  have hLt : dyadicCoverSum K < 2 ^ K := by omega
  exact ⟨hLt, Nat.mul_lt_mul_of_pos_left hLt hN⟩

/-- Pure `SL₂(ℤ)` neighbor-shift law: shifting a left neighbor `(p₀, q₀)` of `p / q` (`q > 0`, `q₀ ≥ 0`)
by `m` preserves the interval Wronskian while guaranteeing `m * q² ≤ q * (q₀ + m * q)`. -/
theorem sl2_neighbor_shift_preserves_wronskian
    (p q p0 q0 m : Int) (hq : 0 < q) (hq0 : 0 ≤ q0) :
    projIntervalWronskian (p0 + m * p) (q0 + m * q) p q =
      projIntervalWronskian p0 q0 p q ∧
    m * (q * q) ≤ q * (q0 + m * q) := by
  constructor
  · unfold projIntervalWronskian
    simp only [Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    omega
  · have hq0q : 0 ≤ q * q0 := Int.mul_nonneg (Int.le_of_lt hq) hq0
    have hDist : q * (q0 + m * q) = q * q0 + m * (q * q) := by
      simp only [Int.mul_add, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    omega

/-- **Theorem 2B (Constructive Graded Measure Zero — Contraction Module without `Classical.choice`):**
Thin composition of `dyadicCoverSum_succ_eq_pow`, `dyadic_cover_lt_inv`, and
`sl2_neighbor_shift_preserves_wronskian`. -/
theorem thm_constructive_graded_measure_zero
    (K N : Nat) (hN : 0 < N)
    (p q p0 q0 m : Int) (hq : 0 < q) (hq0 : 0 ≤ q0) (_hm : 0 ≤ m) :
    (dyadicCoverSum K + 1 = 2 ^ K) ∧
    (dyadicCoverSum K < 2 ^ K) ∧
    (N * dyadicCoverSum K < N * 2 ^ K) ∧
    (projIntervalWronskian (p0 + m * p) (q0 + m * q) p q =
       projIntervalWronskian p0 q0 p q) ∧
    (m * (q * q) ≤ q * (q0 + m * q)) := by
  have hD := dyadic_cover_lt_inv K N hN
  have hS := sl2_neighbor_shift_preserves_wronskian p q p0 q0 m hq hq0
  exact ⟨dyadicCoverSum_succ_eq_pow K, hD.1, hD.2, hS.1, hS.2⟩

/-! ## Section 3: Root-Free Integral Inequalities over `ℤ` with Wronskian Remainders -/

/-- **Theorem 3A0 (Exact Weighted `2 × n` Cauchy–Binet Identity over `ℤ`):**
Unifies both Lagrange–Cauchy–Schwarz and Chebyshev monotonicity in one induction:
`(∑ w_i u_i x_i)(∑ w_j v_j y_j) - (∑ w_i u_i y_i)(∑ w_j v_j x_j) = ∑_{i < j} w_i w_j (u_i v_j - u_j v_i)(x_i y_j - x_j y_i)`. -/
theorem thm_weighted_cauchy_binet_identity
    (n : Nat) (w u v x y : Nat → Int) :
    sumFin n (fun i => w i * (u i * x i)) *
      sumFin n (fun i => w i * (v i * y i)) -
    sumFin n (fun i => w i * (u i * y i)) *
      sumFin n (fun i => w i * (v i * x i)) =
    sumPairsLt n (fun i j => w i * w j * ((u i * v j - u j * v i) * (x i * y j - x j * y i))) := by
  induction n with
  | zero =>
    simp [sumFin, sumPairsLt]
  | succ n ih =>
    simp only [sumFin, sumPairsLt]
    have hCross :
        sumFin n (fun i => w i * (u i * x i)) * (w n * (v n * y n)) +
        (w n * (u n * x n)) * sumFin n (fun i => w i * (v i * y i)) -
        sumFin n (fun i => w i * (u i * y i)) * (w n * (v n * x n)) -
        (w n * (u n * y n)) * sumFin n (fun i => w i * (v i * x i)) =
        sumFin n (fun i => w i * w n * ((u i * v n - u n * v i) * (x i * y n - x n * y i))) := by
      rw [← sumFin_mul_right n _ (w n * (v n * y n)),
          ← sumFin_mul_left n (w n * (u n * x n)) _,
          ← sumFin_mul_right n _ (w n * (v n * x n)),
          ← sumFin_mul_left n (w n * (u n * y n)) _]
      rw [← sumFin_add, ← sumFin_sub, ← sumFin_sub]
      congr 1; funext i
      simp only [Int.sub_mul, Int.mul_sub,
                 Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      omega
    have hExpand :
        (sumFin n (fun i => w i * (u i * x i)) + w n * (u n * x n)) *
          (sumFin n (fun i => w i * (v i * y i)) + w n * (v n * y n)) -
        (sumFin n (fun i => w i * (u i * y i)) + w n * (u n * y n)) *
          (sumFin n (fun i => w i * (v i * x i)) + w n * (v n * x n)) =
        (sumFin n (fun i => w i * (u i * x i)) * sumFin n (fun i => w i * (v i * y i)) -
         sumFin n (fun i => w i * (u i * y i)) * sumFin n (fun i => w i * (v i * x i))) +
        (sumFin n (fun i => w i * (u i * x i)) * (w n * (v n * y n)) +
         (w n * (u n * x n)) * sumFin n (fun i => w i * (v i * y i)) -
         sumFin n (fun i => w i * (u i * y i)) * (w n * (v n * x n)) -
         (w n * (u n * y n)) * sumFin n (fun i => w i * (v i * x i))) := by
      simp only [Int.add_mul, Int.mul_add,
                 Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      omega
    rw [hExpand, ih, hCross]

/-- **Theorem 3A (Exact Weighted Lagrange–Cauchy–Schwarz Identity over `ℤ`):**
Direct specialization of `thm_weighted_cauchy_binet_identity` with `(u, v) = (x, y) = (a, b)`. -/
theorem thm_weighted_lagrange_cauchy_schwarz_identity
    (n : Nat) (w a b : Nat → Int) :
    sumFin n (fun i => w i * (a i * a i)) *
      sumFin n (fun i => w i * (b i * b i)) -
    sumFin n (fun i => w i * (a i * b i)) *
      sumFin n (fun i => w i * (a i * b i)) =
    sumPairsLt n (fun i j => w i * w j * ((a i * b j - a j * b i) * (a i * b j - a j * b i))) := by
  have h := thm_weighted_cauchy_binet_identity n w a b a b
  have hBA : sumFin n (fun i => w i * (b i * a i)) = sumFin n (fun i => w i * (a i * b i)) := by
    congr 1; funext i; simp only [Int.mul_comm]
  rwa [hBA] at h

/-- **Corollary 3A' (Weighted Cauchy–Schwarz Inequality over `ℤ`):**
For non-negative weights `w_i ≥ 0`, `(∑ w_i a_i b_i)² ≤ (∑ w_i a_i²)(∑ w_i b_i²)`. -/
theorem thm_weighted_cauchy_schwarz_nonneg
    (n : Nat) (w a b : Nat → Int) :
    (∀ i, i < n → 0 ≤ w i) →
    sumFin n (fun i => w i * (a i * b i)) *
      sumFin n (fun i => w i * (a i * b i)) ≤
    sumFin n (fun i => w i * (a i * a i)) *
      sumFin n (fun i => w i * (b i * b i)) := by
  intro hw
  have hId := thm_weighted_lagrange_cauchy_schwarz_identity n w a b
  have hRem : 0 ≤ sumPairsLt n
      (fun i j => w i * w j * ((a i * b j - a j * b i) * (a i * b j - a j * b i))) :=
    sumPairsLt_nonneg n _ (fun i j hij hjn =>
      Int.mul_nonneg
        (Int.mul_nonneg (hw i (Nat.lt_trans hij hjn)) (hw j hjn))
        (int_sq_nonneg (a i * b j - a j * b i)))
  exact Int.le_of_sub_nonneg (hId ▸ hRem)

/-- **Theorem 3B (Exact Weighted Chebyshev Identity over `ℤ`):**
Direct specialization of `thm_weighted_cauchy_binet_identity` with `(u, v) = (1, a)`, `(x, y) = (1, b)`. -/
theorem thm_weighted_chebyshev_identity
    (n : Nat) (w a b : Nat → Int) :
    sumFin n w * sumFin n (fun i => w i * (a i * b i)) -
    sumFin n (fun i => w i * a i) * sumFin n (fun i => w i * b i) =
    sumPairsLt n (fun i j => w i * w j * ((a i - a j) * (b i - b j))) := by
  have h := thm_weighted_cauchy_binet_identity n w (fun _ => 1) a (fun _ => 1) b
  simpa only [Int.one_mul, Int.mul_one, Int.sub_mul, Int.mul_sub,
              Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] using
    (show sumFin n (fun i => w i * (1 * 1)) * sumFin n (fun i => w i * (a i * b i)) -
          sumFin n (fun i => w i * (1 * b i)) * sumFin n (fun i => w i * (a i * 1)) =
          sumPairsLt n (fun i j => w i * w j * ((a i - a j) * (b i - b j))) from by
      rw [h]; congr 1; funext i j; simp only [Int.one_mul, Int.mul_one, Int.sub_mul, Int.mul_sub]; omega)

/-- **Corollary 3B' (Weighted Chebyshev Monotonicity Inequality over `ℤ`):**
When `w_i ≥ 0` and `(a_i - a_j)(b_i - b_j) ≥ 0` for all `i < j < n`,
`(∑ w_i a_i)(∑ w_i b_i) ≤ (∑ w_i)(∑ w_i a_i b_i)`. -/
theorem thm_weighted_chebyshev_nonneg
    (n : Nat) (w a b : Nat → Int) :
    (∀ i, i < n → 0 ≤ w i) →
    (∀ i j, i < j → j < n → 0 ≤ (a i - a j) * (b i - b j)) →
    sumFin n (fun i => w i * a i) * sumFin n (fun i => w i * b i) ≤
      sumFin n w * sumFin n (fun i => w i * (a i * b i)) := by
  intro hw hMono
  have hId := thm_weighted_chebyshev_identity n w a b
  have hRem : 0 ≤ sumPairsLt n (fun i j => w i * w j * ((a i - a j) * (b i - b j))) :=
    sumPairsLt_nonneg n _ (fun i j hij hjn =>
      Int.mul_nonneg
        (Int.mul_nonneg (hw i (Nat.lt_trans hij hjn)) (hw j hjn))
        (hMono i j hij hjn))
  exact Int.le_of_sub_nonneg (hId ▸ hRem)

/-- **Theorem 3C (Root-Free `L²` Minkowski Triangle Inequality over `ℤ`):**
With `S_aa = ∑ w_i a_i²`, `S_bb = ∑ w_i b_i²`, and `S_sum = ∑ w_i (a_i + b_i)²`,
`(S_sum - S_aa - S_bb)² ≤ 4 S_aa S_bb` without square roots or division. -/
theorem thm_root_free_minkowski_l2
    (n : Nat) (w a b : Nat → Int) :
    (∀ i, i < n → 0 ≤ w i) →
    let S_aa := sumFin n (fun i => w i * (a i * a i))
    let S_bb := sumFin n (fun i => w i * (b i * b i))
    let S_sum := sumFin n (fun i => w i * ((a i + b i) * (a i + b i)))
    (S_sum - S_aa - S_bb) * (S_sum - S_aa - S_bb) ≤ 4 * (S_aa * S_bb) := by
  intro hw
  dsimp only
  have hExpand :
      sumFin n (fun i => w i * ((a i + b i) * (a i + b i))) -
      sumFin n (fun i => w i * (a i * a i)) -
      sumFin n (fun i => w i * (b i * b i)) =
      2 * sumFin n (fun i => w i * (a i * b i)) := by
    have h2 : ∀ u : Int, 2 * u = u + u := by intro u; omega
    rw [h2, ← sumFin_add, ← sumFin_sub, ← sumFin_sub]
    congr 1; funext i
    simp only [Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    omega
  rw [hExpand]
  have hCS := thm_weighted_cauchy_schwarz_nonneg n w a b hw
  have hFour :
      (2 * sumFin n (fun i => w i * (a i * b i))) *
        (2 * sumFin n (fun i => w i * (a i * b i))) =
      4 * (sumFin n (fun i => w i * (a i * b i)) *
           sumFin n (fun i => w i * (a i * b i))) := by
    simp only [Int.mul_left_comm, Int.mul_comm]
    omega
  rw [hFour]
  exact Int.mul_le_mul_of_nonneg_left hCS (by decide)

/-! ### Integer Young–Legendre Inequality and Variational Hölder–Young Duality -/

/-- Helper geometric series `∑_{r=0}^{d-1} a^r b^{d-1-r}` over `Int`. -/
private def geomDiffSum (a b : Int) : Nat → Int
  | 0 => 0
  | d + 1 => geomDiffSum a b d * b + a ^ d

private theorem geomDiffSum_mul_sub (a b : Int) (d : Nat) :
    (a - b) * geomDiffSum a b d = a ^ d - b ^ d := by
  induction d with
  | zero =>
    simp [geomDiffSum]
  | succ d ih =>
    simp only [geomDiffSum, Int.mul_add, Int.pow_succ]
    have h1 : (a - b) * (geomDiffSum a b d * b) = ((a - b) * geomDiffSum a b d) * b := by
      simp only [Int.mul_assoc]
    rw [h1, ih]
    simp only [Int.sub_mul, Int.mul_sub, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    omega

private theorem geomDiffSum_lower_bound (a b : Int) (d : Nat)
    (hb : 0 ≤ b) (hba : b ≤ a) :
    (d : Int) * b ^ (d - 1) ≤ geomDiffSum a b d := by
  induction d with
  | zero =>
    change 0 * b ^ 0 ≤ 0
    rw [Int.zero_mul]
    exact Int.le_refl 0
  | succ d ih =>
    cases d with
    | zero =>
      change 1 * b ^ 0 ≤ 0 * b + a ^ 0
      rw [Int.pow_zero, Int.pow_zero, Int.zero_mul, Int.zero_add, Int.one_mul]
      exact Int.le_refl 1
    | succ d' =>
      change ((d' + 1 + 1 : Nat) : Int) * b ^ (d' + 1) ≤ geomDiffSum a b (d' + 1) * b + a ^ (d' + 1)
      have hTerm1 : ((d' + 1 : Nat) : Int) * b ^ (d' + 1) ≤ geomDiffSum a b (d' + 1) * b := by
        have hMul := Int.mul_le_mul_of_nonneg_right ih hb
        have hSub : d' + 1 - 1 = d' := rfl
        rw [hSub] at hMul
        have hPow : ((d' + 1 : Nat) : Int) * b ^ d' * b = ((d' + 1 : Nat) : Int) * b ^ (d' + 1) := by
          rw [Int.pow_succ, Int.mul_assoc]
        rwa [hPow] at hMul
      have hTerm2 : b ^ (d' + 1) ≤ a ^ (d' + 1) := by
        clear hTerm1 ih
        induction (d' + 1) with
        | zero =>
          rw [Int.pow_zero, Int.pow_zero]
          exact Int.le_refl 1
        | succ e ihe =>
          rw [Int.pow_succ, Int.pow_succ]
          exact Int.mul_le_mul ihe hba hb (Int.pow_nonneg (Int.le_trans hb hba))
      have hCast : ((d' + 1 + 1 : Nat) : Int) * b ^ (d' + 1) =
          ((d' + 1 : Nat) : Int) * b ^ (d' + 1) + b ^ (d' + 1) := by
        rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
      rw [hCast]
      exact Int.add_le_add hTerm1 hTerm2

private theorem geomDiffSum_upper_bound (a b : Int) (d : Nat)
    (hb : 0 ≤ b) (hba : b ≤ a) :
    geomDiffSum a b d ≤ (d : Int) * a ^ (d - 1) := by
  induction d with
  | zero =>
    change 0 ≤ 0 * a ^ 0
    rw [Int.zero_mul]
    exact Int.le_refl 0
  | succ d ih =>
    cases d with
    | zero =>
      change 0 * b + a ^ 0 ≤ 1 * a ^ 0
      rw [Int.pow_zero, Int.zero_mul, Int.zero_add, Int.one_mul]
      exact Int.le_refl 1
    | succ d' =>
      change geomDiffSum a b (d' + 1) * b + a ^ (d' + 1) ≤ ((d' + 1 + 1 : Nat) : Int) * a ^ (d' + 1)
      have ha : 0 ≤ a := Int.le_trans hb hba
      have hTerm1 : geomDiffSum a b (d' + 1) * b ≤ ((d' + 1 : Nat) : Int) * a ^ (d' + 1) := by
        have hSub : d' + 1 - 1 = d' := rfl
        rw [hSub] at ih
        have h1 : geomDiffSum a b (d' + 1) * b ≤ ((d' + 1 : Nat) : Int) * a ^ d' * b :=
          Int.mul_le_mul_of_nonneg_right ih hb
        have hNonneg : 0 ≤ ((d' + 1 : Nat) : Int) * a ^ d' :=
          Int.mul_nonneg (Int.natCast_nonneg _) (Int.pow_nonneg ha)
        have h2 : ((d' + 1 : Nat) : Int) * a ^ d' * b ≤ ((d' + 1 : Nat) : Int) * a ^ d' * a :=
          Int.mul_le_mul_of_nonneg_left hba hNonneg
        have hPow : ((d' + 1 : Nat) : Int) * a ^ d' * a = ((d' + 1 : Nat) : Int) * a ^ (d' + 1) := by
          rw [Int.pow_succ, Int.mul_assoc]
        exact Int.le_trans h1 (hPow ▸ h2)
      have hCast : ((d' + 1 + 1 : Nat) : Int) * a ^ (d' + 1) =
          ((d' + 1 : Nat) : Int) * a ^ (d' + 1) + a ^ (d' + 1) := by
        rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
      rw [hCast]
      exact Int.add_le_add hTerm1 (Int.le_refl _)

private theorem integer_young_ordered (m k : Nat) (a b : Int)
    (hb : 0 ≤ b) (hba : b ≤ a) :
    ((m + k : Nat) : Int) * (a ^ m * b ^ k) ≤
    (m : Int) * a ^ (m + k) + (k : Int) * b ^ (m + k) := by
  cases m with
  | zero =>
    simp only [Nat.zero_add, Int.pow_zero, Int.one_mul, Int.natCast_zero, Int.zero_mul, Int.zero_add]
    exact Int.le_refl _
  | succ m' =>
    cases k with
    | zero =>
      simp only [Nat.add_zero, Int.pow_zero, Int.mul_one, Int.natCast_zero, Int.zero_mul, Int.add_zero]
      exact Int.le_refl _
    | succ k' =>
      let m := m' + 1
      let k := k' + 1
      have ha : 0 ≤ a := Int.le_trans hb hba
      have hLow : (k : Int) * b ^ k' ≤ geomDiffSum a b k :=
        geomDiffSum_lower_bound a b k hb hba
      have hHigh : geomDiffSum a b m ≤ (m : Int) * a ^ m' :=
        geomDiffSum_upper_bound a b m hb hba
      have hTermA : ((m * k : Nat) : Int) * (a ^ m * b ^ k') ≤
          (m : Int) * a ^ m * geomDiffSum a b k := by
        have hPowNonneg : 0 ≤ a ^ m := Int.pow_nonneg ha
        have hMul := Int.mul_le_mul_of_nonneg_left hLow
          (Int.mul_nonneg (Int.natCast_nonneg m) hPowNonneg)
        have hEq : (m : Int) * a ^ m * ((k : Int) * b ^ k') =
            ((m * k : Nat) : Int) * (a ^ m * b ^ k') := by
          simp only [Int.natCast_mul, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        simpa [hEq] using hMul
      have hTermB : (k : Int) * b ^ k * geomDiffSum a b m ≤
          ((m * k : Nat) : Int) * (a ^ m * b ^ k') := by
        have hPowNonneg : 0 ≤ b ^ k := Int.pow_nonneg hb
        have hMul := Int.mul_le_mul_of_nonneg_left hHigh
          (Int.mul_nonneg (Int.natCast_nonneg k) hPowNonneg)
        have hEq : (k : Int) * b ^ k * ((m : Int) * a ^ m') =
            ((m * k : Nat) : Int) * (a ^ m' * b ^ k) := by
          simp only [Int.natCast_mul, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        have hStep : a ^ m' * b ^ k ≤ a ^ m * b ^ k' := by
          change a ^ m' * b ^ (k' + 1) ≤ a ^ (m' + 1) * b ^ k'
          simp only [Int.pow_succ]
          have hNonneg : 0 ≤ a ^ m' * b ^ k' :=
            Int.mul_nonneg (Int.pow_nonneg ha) (Int.pow_nonneg hb)
          have hRe1 : a ^ m' * (b ^ k' * b) = (a ^ m' * b ^ k') * b := by
            simp only [Int.mul_assoc]
          have hRe2 : (a ^ m' * a) * b ^ k' = (a ^ m' * b ^ k') * a := by
            simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
          rw [hRe1, hRe2]
          exact Int.mul_le_mul_of_nonneg_left hba hNonneg
        have hMul2 := Int.mul_le_mul_of_nonneg_left hStep (Int.natCast_nonneg (m * k))
        exact Int.le_trans (hEq ▸ hMul) hMul2
      have hDiffNonneg : 0 ≤ (m : Int) * a ^ m * geomDiffSum a b k -
          (k : Int) * b ^ k * geomDiffSum a b m :=
        Int.sub_nonneg_of_le (Int.le_trans hTermB hTermA)
      have hProdNonneg : 0 ≤ (a - b) * ((m : Int) * a ^ m * geomDiffSum a b k -
          (k : Int) * b ^ k * geomDiffSum a b m) :=
        Int.mul_nonneg (Int.sub_nonneg_of_le hba) hDiffNonneg
      have hExpand : (a - b) * ((m : Int) * a ^ m * geomDiffSum a b k -
          (k : Int) * b ^ k * geomDiffSum a b m) =
          (m : Int) * a ^ (m + k) + (k : Int) * b ^ (m + k) -
            ((m + k : Nat) : Int) * (a ^ m * b ^ k) := by
        have h1 : (a - b) * ((m : Int) * a ^ m * geomDiffSum a b k) =
            (m : Int) * a ^ m * ((a - b) * geomDiffSum a b k) := by
          simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        have h2 : (a - b) * ((k : Int) * b ^ k * geomDiffSum a b m) =
            (k : Int) * b ^ k * ((a - b) * geomDiffSum a b m) := by
          simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        rw [Int.mul_sub, h1, h2, geomDiffSum_mul_sub, geomDiffSum_mul_sub]
        simp only [Int.pow_add, Int.natCast_add, Int.add_mul, Int.mul_add, Int.mul_sub, Int.sub_mul,
                   Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        omega
      exact Int.le_of_sub_nonneg (hExpand ▸ hProdNonneg)

/-- **Theorem 3D (Root-Free Integer Young–Legendre Inequality):**
For all `m, k : Nat` and non-negative integers `a, b ≥ 0`:
`(m + k) · a^m b^k ≤ m · a^{m+k} + k · b^{m+k}` (zero division, zero roots, zero `Classical.choice`). -/
theorem thm_integer_young_inequality
    (m k : Nat) (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ((m + k : Nat) : Int) * (a ^ m * b ^ k) ≤
    (m : Int) * a ^ (m + k) + (k : Int) * b ^ (m + k) := by
  match Int.le_total b a with
  | Or.inl hba => exact integer_young_ordered m k a b hb hba
  | Or.inr hab =>
    have hSym := integer_young_ordered k m b a ha hab
    have h1 : ((k + m : Nat) : Int) * (b ^ k * a ^ m) =
        ((m + k : Nat) : Int) * (a ^ m * b ^ k) := by
      simp only [Nat.add_comm, Int.mul_comm]
    have h2 : (k : Int) * b ^ (k + m) + (m : Int) * a ^ (k + m) =
        (m : Int) * a ^ (m + k) + (k : Int) * b ^ (m + k) := by
      simp only [Nat.add_comm, Int.add_comm]
    rw [h1, h2] at hSym
    exact hSym

/-- **Theorem 3E (Variational Root-Free Hölder–Young Inequality for Rational Conjugate Exponents):**
For any `m, k, n : Nat`, non-negative scales `u, v ≥ 0`, and non-negative weights/functions
`w_i, a_i, b_i ≥ 0`, for conjugate exponents `p = (m + k) / m`, `q = (m + k) / k`:
`(m + k) u^m v^k ∑ w_i a_i^m b_i^k ≤ m u^{m+k} ∑ w_i a_i^{m+k} + k v^{m+k} ∑ w_i b_i^{m+k}`. -/
theorem thm_variational_holder_young_inequality
    (m k n : Nat) (w a b : Nat → Int) (u v : Int) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (∀ i, i < n → 0 ≤ w i ∧ 0 ≤ a i ∧ 0 ≤ b i) →
    ((m + k : Nat) : Int) * (u ^ m * v ^ k) * sumFin n (fun i => w i * (a i ^ m * b i ^ k)) ≤
    (m : Int) * u ^ (m + k) * sumFin n (fun i => w i * a i ^ (m + k)) +
    (k : Int) * v ^ (m + k) * sumFin n (fun i => w i * b i ^ (m + k)) := by
  intro hNonneg
  rw [← sumFin_mul_left n _ _, ← sumFin_mul_left n _ _, ← sumFin_mul_left n _ _, ← sumFin_add]
  apply sumFin_le
  intro i hi
  rcases hNonneg i hi with ⟨hw, ha, hb⟩
  have hY := thm_integer_young_inequality m k (u * a i) (v * b i)
    (Int.mul_nonneg hu ha) (Int.mul_nonneg hv hb)
  have hW := Int.mul_le_mul_of_nonneg_left hY hw
  have hL : w i * (((m + k : Nat) : Int) * ((u * a i) ^ m * (v * b i) ^ k)) =
      ((m + k : Nat) : Int) * (u ^ m * v ^ k) * (w i * (a i ^ m * b i ^ k)) := by
    simp only [Int.mul_pow, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have hR : w i * ((m : Int) * (u * a i) ^ (m + k) + (k : Int) * (v * b i) ^ (m + k)) =
      (m : Int) * u ^ (m + k) * (w i * a i ^ (m + k)) +
      (k : Int) * v ^ (m + k) * (w i * b i ^ (m + k)) := by
    simp only [Int.mul_pow, Int.mul_add, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  rw [hL, hR] at hW
  exact hW

/-- Constructive Bernoulli lower bound in `ℤ` (no division, no `Classical.choice`):
for all `D, x : Nat` with `D ≤ x`, `(x - D) * x^D ≤ x * (x - 1)^D` (written in `Int` as
`((x : Int) - (D : Int)) * (x : Int) ^ D ≤ (x : Int) * ((x : Int) - 1) ^ D` for `1 ≤ x`). -/
private theorem int_bernoulli_ratio_bound (D : Nat) (x : Int) (hx : 1 ≤ x) :
    (x - (D : Int)) * x ^ D ≤ x * (x - 1) ^ D := by
  induction D with
  | zero =>
    simp only [Int.natCast_zero, Int.sub_zero, Int.pow_zero, Int.mul_one]
    exact Int.le_refl x
  | succ D ih =>
    have hx1 : 0 ≤ x - 1 := Int.sub_nonneg_of_le hx
    have hMul := Int.mul_le_mul_of_nonneg_left ih hx1
    have hR : (x - 1) * (x * (x - 1) ^ D) = x * (x - 1) ^ (D + 1) := by
      rw [Int.pow_succ]
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have hL : (x - 1) * ((x - (D : Int)) * x ^ D) =
        ((x - ((D + 1 : Nat) : Int)) * x + (D : Int)) * x ^ D := by
      rw [Int.natCast_add, Int.natCast_one]
      simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one,
                 Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      omega
    have hStep : (x - ((D + 1 : Nat) : Int)) * x ^ (D + 1) ≤
        ((x - ((D + 1 : Nat) : Int)) * x + (D : Int)) * x ^ D := by
      have hPow : (x - ((D + 1 : Nat) : Int)) * x ^ (D + 1) =
          ((x - ((D + 1 : Nat) : Int)) * x) * x ^ D := by
        rw [Int.pow_succ]
        simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      rw [hPow]
      exact Int.mul_le_mul_of_nonneg_right
        (Int.le_add_of_nonneg_right (Int.natCast_nonneg D))
        (Int.pow_nonneg (Int.le_trans (by decide : (0 : Int) ≤ 1) hx))
    rw [hL, hR] at hMul
    exact Int.le_trans hStep hMul

/-- Constructive discrete root bracket: given `S_A, S_B, Q : Nat` with `0 < S_A` and `0 < d`,
returns `p : Nat` such that `S_A * p^d ≤ S_B * Q^d < S_A * (p + 1)^d` (scanning down from `S_B * Q`). -/
private def findMaxNatLe (P : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => if P (n + 1) then n + 1 else findMaxNatLe P n

private theorem findMaxNatLe_spec (P : Nat → Bool) (bound : Nat) :
    P 0 = true →
    P (bound + 1) = false →
    let p := findMaxNatLe P bound
    P p = true ∧ P (p + 1) = false := by
  intro h0 hb
  induction bound with
  | zero =>
    exact ⟨h0, hb⟩
  | succ n ih =>
    unfold findMaxNatLe
    dsimp only
    cases hPn : P (n + 1) with
    | true =>
      exact ⟨hPn, hb⟩
    | false =>
      exact ih hPn

private theorem int_eq_zero_of_pow_eq_zero (x : Int) (e : Nat) (he : 0 < e) (h : x ^ e = 0) :
    x = 0 := by
  induction e with
  | zero => omega
  | succ e ih =>
    cases e with
    | zero =>
      rw [Int.pow_succ, Int.pow_zero, Int.one_mul] at h
      exact h
    | succ e' =>
      rw [Int.pow_succ] at h
      match Int.mul_eq_zero.mp h with
      | Or.inl hp => exact ih (Nat.succ_pos e') hp
      | Or.inr hx => exact hx

private theorem sumFin_term_le_of_nonneg (n i : Nat) (f : Nat → Int)
    (hi : i < n) (hf : ∀ j, j < n → 0 ≤ f j) :
    f i ≤ sumFin n f := by
  induction n with
  | zero => omega
  | succ n ih =>
    change f i ≤ sumFin n f + f n
    match Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
    | Or.inl hlt =>
      exact Int.le_trans
        (ih hlt (fun j hj => hf j (Nat.lt_succ_of_lt hj)))
        (Int.le_add_of_nonneg_right (hf n (Nat.lt_succ_self n)))
    | Or.inr heq =>
      subst heq
      exact Int.le_add_of_nonneg_left
        (sumFin_nonneg i f (fun j hj => hf j (Nat.lt_trans hj hi)))

private theorem nat_sb_mul_pow_lt (sbN Q d : Nat) (hQ : 1 ≤ Q) (hd : 1 ≤ d) :
    sbN * Q ^ d < (sbN * Q + 1) ^ d := by
  cases sbN with
  | zero =>
    simp only [Nat.zero_mul, Nat.zero_add, Nat.one_pow]
    exact Nat.zero_lt_one
  | succ s =>
    cases d with
    | zero => omega
    | succ e =>
      rw [Nat.pow_succ, Nat.pow_succ]
      have hRe : (s + 1) * (Q ^ e * Q) = Q ^ e * ((s + 1) * Q) := by
        rw [Nat.mul_comm (Q ^ e) Q, ← Nat.mul_assoc, Nat.mul_comm ((s + 1) * Q) (Q ^ e)]
      rw [hRe]
      have hStep1 : Q ^ e * ((s + 1) * Q) < Q ^ e * ((s + 1) * Q + 1) :=
        Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (Nat.pow_pos hQ)
      have hQle : Q ≤ (s + 1) * Q + 1 :=
        Nat.le_succ_of_le (Nat.le_mul_of_pos_left Q (Nat.succ_pos s))
      have hStep2 : Q ^ e * ((s + 1) * Q + 1) ≤ ((s + 1) * Q + 1) ^ e * ((s + 1) * Q + 1) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hQle e)
      exact Nat.lt_of_lt_of_le hStep1 hStep2

private theorem mul3_swap (x y z : Int) : x * (y * z) = x * z * y := by
  rw [Int.mul_comm y z, ← Int.mul_assoc]

private theorem int_pow_le_pow_left {a b : Int} (e : Nat) (ha : 0 ≤ a) (hab : a ≤ b) :
    a ^ e ≤ b ^ e := by
  induction e with
  | zero => rw [Int.pow_zero, Int.pow_zero]; exact Int.le_refl 1
  | succ e ih =>
    rw [Int.pow_succ, Int.pow_succ]
    exact Int.mul_le_mul ih hab ha (Int.pow_nonneg (Int.le_trans ha hab))

private theorem int_pow_lt_pow_left {a b : Int} (e : Nat) (he : 0 < e) (ha : 0 ≤ a) (hab : a < b) :
    a ^ e < b ^ e := by
  induction e with
  | zero => omega
  | succ e ih =>
    cases e with
    | zero =>
      rw [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.pow_succ, Int.pow_zero, Int.one_mul]
      exact hab
    | succ e' =>
      have hPrev := ih (Nat.succ_pos e')
      have hBpos : 0 < b := Int.lt_of_le_of_lt ha hab
      rw [show a ^ (e' + 1 + 1) = a ^ (e' + 1) * a from Int.pow_succ a (e' + 1),
          show b ^ (e' + 1 + 1) = b ^ (e' + 1) * b from Int.pow_succ b (e' + 1)]
      exact Int.lt_of_le_of_lt
        (Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hab) (Int.pow_nonneg ha))
        (Int.mul_lt_mul_of_pos_right hPrev hBpos)

/-- **Theorem 3F (Full Constructive Multiplicative Hölder Inequality over `ℤ`):**
For ALL `m, k, n : Nat` and non-negative weights and sequences `w_i, a_i, b_i ≥ 0`:
`(∑ w_i a_i^m b_i^k)^{m+k} ≤ (∑ w_i a_i^{m+k})^m · (∑ w_i b_i^{m+k})^k`
(`0 Mathlib`, `0 Classical.choice`, `0 sorryAx`, zero roots, zero division). -/
theorem thm_multiplicative_holder_inequality
    (m k n : Nat) (w a b : Nat → Int) :
    (∀ i, i < n → 0 ≤ w i ∧ 0 ≤ a i ∧ 0 ≤ b i) →
    (sumFin n (fun i => w i * (a i ^ m * b i ^ k))) ^ (m + k) ≤
    (sumFin n (fun i => w i * a i ^ (m + k))) ^ m *
    (sumFin n (fun i => w i * b i ^ (m + k))) ^ k := by
  intro hNonneg
  cases m with
  | zero =>
    simp only [Nat.zero_add, Int.pow_zero, Int.one_mul]
    exact Int.le_refl _
  | succ m' =>
    cases k with
    | zero =>
      simp only [Nat.add_zero, Int.pow_zero, Int.mul_one]
      exact Int.le_refl _
    | succ k' =>
      let M := m' + 1
      let K := k' + 1
      let d := M + K
      let Sab := sumFin n (fun i => w i * (a i ^ M * b i ^ K))
      let SA := sumFin n (fun i => w i * a i ^ d)
      let SB := sumFin n (fun i => w i * b i ^ d)
      change Sab ^ d ≤ SA ^ M * SB ^ K
      have hdPos : 0 < d := by dsimp only [d, M, K]; omega
      have hSab0 : 0 ≤ Sab := sumFin_nonneg n _ (fun i hi =>
        let h := hNonneg i hi
        Int.mul_nonneg h.1 (Int.mul_nonneg (Int.pow_nonneg h.2.1) (Int.pow_nonneg h.2.2)))
      have hSA0 : 0 ≤ SA := sumFin_nonneg n _ (fun i hi =>
        let h := hNonneg i hi
        Int.mul_nonneg h.1 (Int.pow_nonneg h.2.1))
      have hSB0 : 0 ≤ SB := sumFin_nonneg n _ (fun i hi =>
        let h := hNonneg i hi
        Int.mul_nonneg h.1 (Int.pow_nonneg h.2.2))
      cases hSAz : decide (SA = 0) with
      | true =>
        have hSAeq : SA = 0 := of_decide_eq_true hSAz
        have hTerm0 : ∀ i, i < n → w i * (a i ^ M * b i ^ K) = 0 := by
          intro i hi
          have h := hNonneg i hi
          have hle := sumFin_term_le_of_nonneg n i (fun j => w j * a j ^ d) hi
            (fun j hj => Int.mul_nonneg (hNonneg j hj).1 (Int.pow_nonneg (hNonneg j hj).2.1))
          have hwa0 : w i * a i ^ d = 0 := by
            have hnn : 0 ≤ w i * a i ^ d := Int.mul_nonneg h.1 (Int.pow_nonneg h.2.1)
            change w i * a i ^ d ≤ SA at hle
            omega
          match Int.mul_eq_zero.mp hwa0 with
          | Or.inl hw0 => rw [hw0, Int.zero_mul]
          | Or.inr haPow0 =>
            have ha0 := int_eq_zero_of_pow_eq_zero (a i) d hdPos haPow0
            rw [ha0]
            have h0M : (0 : Int) ^ M = 0 := by
              change (0 : Int) ^ (m' + 1) = 0
              rw [Int.pow_succ, Int.mul_zero]
            rw [h0M, Int.zero_mul, Int.mul_zero]
        have hSabEq : Sab = 0 := by
          have hSum0 : ∀ t, t ≤ n → sumFin t (fun i => w i * (a i ^ M * b i ^ K)) = 0 := by
            intro t ht
            induction t with
            | zero => rfl
            | succ t iht =>
              change sumFin t _ + w t * (a t ^ M * b t ^ K) = 0
              rw [iht (Nat.le_of_succ_le ht), hTerm0 t (Nat.lt_of_succ_le ht), Int.add_zero]
          exact hSum0 n (Nat.le_refl n)
        rw [hSabEq, hSAeq]
        have h0d : (0 : Int) ^ d = 0 := by
          rw [show d = (m' + K) + 1 by dsimp only [d, M]; omega, Int.pow_succ, Int.mul_zero]
        have h0M : (0 : Int) ^ M = 0 := by
          change (0 : Int) ^ (m' + 1) = 0
          rw [Int.pow_succ, Int.mul_zero]
        rw [h0d, h0M, Int.zero_mul]
        exact Int.le_refl 0
      | false =>
        have hSApos : 0 < SA := by
          have : SA ≠ 0 := of_decide_eq_false hSAz
          omega
        cases hSBz : decide (SB = 0) with
        | true =>
          have hSBeq : SB = 0 := of_decide_eq_true hSBz
          have hTerm0 : ∀ i, i < n → w i * (a i ^ M * b i ^ K) = 0 := by
            intro i hi
            have h := hNonneg i hi
            have hle := sumFin_term_le_of_nonneg n i (fun j => w j * b j ^ d) hi
              (fun j hj => Int.mul_nonneg (hNonneg j hj).1 (Int.pow_nonneg (hNonneg j hj).2.2))
            have hwb0 : w i * b i ^ d = 0 := by
              have hnn : 0 ≤ w i * b i ^ d := Int.mul_nonneg h.1 (Int.pow_nonneg h.2.2)
              change w i * b i ^ d ≤ SB at hle
              omega
            match Int.mul_eq_zero.mp hwb0 with
            | Or.inl hw0 => rw [hw0, Int.zero_mul]
            | Or.inr hbPow0 =>
              have hb0 := int_eq_zero_of_pow_eq_zero (b i) d hdPos hbPow0
              rw [hb0]
              have h0K : (0 : Int) ^ K = 0 := by
                change (0 : Int) ^ (k' + 1) = 0
                rw [Int.pow_succ, Int.mul_zero]
              rw [h0K, Int.mul_zero, Int.mul_zero]
          have hSabEq : Sab = 0 := by
            have hSum0 : ∀ t, t ≤ n → sumFin t (fun i => w i * (a i ^ M * b i ^ K)) = 0 := by
              intro t ht
              induction t with
              | zero => rfl
              | succ t iht =>
                change sumFin t _ + w t * (a t ^ M * b t ^ K) = 0
                rw [iht (Nat.le_of_succ_le ht), hTerm0 t (Nat.lt_of_succ_le ht), Int.add_zero]
            exact hSum0 n (Nat.le_refl n)
          rw [hSabEq, hSBeq]
          have h0d : (0 : Int) ^ d = 0 := by
            rw [show d = (m' + K) + 1 by dsimp only [d, M]; omega, Int.pow_succ, Int.mul_zero]
          have h0K : (0 : Int) ^ K = 0 := by
            change (0 : Int) ^ (k' + 1) = 0
            rw [Int.pow_succ, Int.mul_zero]
          rw [h0d, h0K, Int.mul_zero]
          exact Int.le_refl 0
        | false =>
          have hSBpos : 0 < SB := by
            have : SB ≠ 0 := of_decide_eq_false hSBz
            omega
          let X : Int := Sab ^ d
          let Y : Int := SA ^ M * SB ^ K
          let D : Nat := M * d
          cases hXY : decide (X ≤ Y) with
          | true => exact of_decide_eq_true hXY
          | false =>
            have hYltX : Y + 1 ≤ X := by
              have : ¬ (X ≤ Y) := of_decide_eq_false hXY
              omega
            have hY0 : 0 ≤ Y := Int.mul_nonneg (Int.pow_nonneg hSA0) (Int.pow_nonneg hSB0)
            let saN : Nat := SA.toNat
            let sbN : Nat := SB.toNat
            let P0 : Nat := D * (Y.toNat + 1) + 1
            let Q : Nat := P0 * saN
            have hSAeqN : (saN : Int) = SA := Int.toNat_of_nonneg hSA0
            have hSBeqN : (sbN : Int) = SB := Int.toNat_of_nonneg hSB0
            have hYeqN : (Y.toNat : Int) = Y := Int.toNat_of_nonneg hY0
            have hSAge1 : 1 ≤ saN := by omega
            have hSBge1 : 1 ≤ sbN := by omega
            have hQge1 : 1 ≤ Q := Nat.mul_pos (Nat.succ_pos _) hSAge1
            let pred : Nat → Bool := fun p => decide (saN * p ^ d ≤ sbN * Q ^ d)
            have hPred0 : pred 0 = true := by
              dsimp only [pred]
              have h0d : (0 : Nat) ^ d = 0 := by
                rw [show d = (m' + K) + 1 by dsimp only [d, M]; omega, Nat.pow_succ, Nat.mul_zero]
              rw [h0d]
              simp
            have hPredBound : pred (sbN * Q + 1) = false := by
              dsimp only [pred]
              apply decide_eq_false
              have h1 := nat_sb_mul_pow_lt sbN Q d hQge1 hdPos
              have h2 : (sbN * Q + 1) ^ d ≤ saN * (sbN * Q + 1) ^ d :=
                Nat.le_mul_of_pos_left _ hSAge1
              exact Nat.not_le_of_gt (Nat.lt_of_lt_of_le h1 h2)
            let p : Nat := findMaxNatLe pred (sbN * Q)
            have hpSpec := findMaxNatLe_spec pred (sbN * Q) hPred0 hPredBound
            have hpLe : saN * p ^ d ≤ sbN * Q ^ d := of_decide_eq_true hpSpec.1
            have hpNextGt : sbN * Q ^ d < saN * (p + 1) ^ d :=
              Nat.lt_of_not_ge (of_decide_eq_false hpSpec.2)
            have hP0le : P0 ≤ p := by
              have hPredP0 : pred P0 = true := by
                dsimp only [pred]
                apply decide_eq_true
                have hQpow : Q ^ d = P0 ^ d * saN ^ d := Nat.mul_pow P0 saN d
                rw [hQpow]
                have hsa_le : saN ≤ saN ^ d := by
                  simpa using Nat.pow_le_pow_right hSAge1 hdPos
                have h1 : saN * P0 ^ d ≤ saN ^ d * P0 ^ d := Nat.mul_le_mul_right _ hsa_le
                have h2 : saN ^ d * P0 ^ d = P0 ^ d * saN ^ d := Nat.mul_comm _ _
                have h3 : P0 ^ d * saN ^ d ≤ sbN * (P0 ^ d * saN ^ d) :=
                  Nat.le_mul_of_pos_left _ hSBge1
                exact Nat.le_trans h1 (h2 ▸ h3)
              match Nat.lt_or_ge p P0 with
              | Or.inr hge => exact hge
              | Or.inl hlt =>
                have hMono : saN * (p + 1) ^ d ≤ saN * P0 ^ d :=
                  Nat.mul_le_mul_left saN (Nat.pow_le_pow_left hlt d)
                have hP0_bound : saN * P0 ^ d ≤ sbN * Q ^ d := of_decide_eq_true hPredP0
                exact absurd hpNextGt (Nat.not_lt_of_ge (Nat.le_trans hMono hP0_bound))
            have hpLeI : SA * (p : Int) ^ d ≤ SB * (Q : Int) ^ d := by
              rw [← hSAeqN, ← hSBeqN]
              exact_mod_cast hpLe
            have hpNextGtI : SB * (Q : Int) ^ d < SA * ((p + 1 : Nat) : Int) ^ d := by
              rw [← hSAeqN, ← hSBeqN]
              exact_mod_cast hpNextGt
            have hVar := thm_variational_holder_young_inequality M K n w a b (p : Int) (Q : Int)
              (Int.natCast_nonneg p) (Int.natCast_nonneg Q) hNonneg
            have hVarBound : (d : Int) * ((p : Int) ^ M * (Q : Int) ^ K) * Sab ≤
                (d : Int) * ((Q : Int) ^ d * SB) := by
              have h1 : (M : Int) * (p : Int) ^ d * SA ≤ (M : Int) * ((Q : Int) ^ d * SB) := by
                have hMul := Int.mul_le_mul_of_nonneg_left hpLeI (Int.natCast_nonneg M)
                rw [mul3_swap (M : Int) SA ((p : Int) ^ d), Int.mul_comm SB ((Q : Int) ^ d)] at hMul
                exact hMul
              have h2 : (K : Int) * (Q : Int) ^ d * SB = (K : Int) * ((Q : Int) ^ d * SB) :=
                Int.mul_assoc (K : Int) ((Q : Int) ^ d) SB
              have hRhs : (M : Int) * (p : Int) ^ d * SA + (K : Int) * (Q : Int) ^ d * SB ≤
                  (d : Int) * ((Q : Int) ^ d * SB) := by
                have hSum := Int.add_le_add h1 (Int.le_refl ((K : Int) * ((Q : Int) ^ d * SB)))
                rw [h2] at *
                have hDist : (M : Int) * ((Q : Int) ^ d * SB) + (K : Int) * ((Q : Int) ^ d * SB) =
                    (d : Int) * ((Q : Int) ^ d * SB) := by
                  rw [← Int.add_mul, ← Int.natCast_add]
                rwa [hDist] at hSum
              exact Int.le_trans hVar hRhs
            have hCore1 : (p : Int) ^ M * Sab ≤ (Q : Int) ^ M * SB := by
              have hFactorPos : (0 : Int) < (d : Int) * (Q : Int) ^ K :=
                Int.mul_pos (by exact_mod_cast hdPos) (Int.pow_pos (by exact_mod_cast hQge1))
              have hL : (d : Int) * ((p : Int) ^ M * (Q : Int) ^ K) * Sab =
                  ((d : Int) * (Q : Int) ^ K) * ((p : Int) ^ M * Sab) := by
                rw [Int.mul_assoc (d : Int) ((p : Int) ^ M * (Q : Int) ^ K) Sab,
                    Int.mul_comm ((p : Int) ^ M) ((Q : Int) ^ K),
                    Int.mul_assoc ((Q : Int) ^ K) ((p : Int) ^ M) Sab,
                    ← Int.mul_assoc (d : Int) ((Q : Int) ^ K) ((p : Int) ^ M * Sab)]
              have hR : (d : Int) * ((Q : Int) ^ d * SB) =
                  ((d : Int) * (Q : Int) ^ K) * ((Q : Int) ^ M * SB) := by
                have hQd : (Q : Int) ^ d = (Q : Int) ^ K * (Q : Int) ^ M := by
                  rw [Int.pow_add (Q : Int) M K, Int.mul_comm]
                rw [hQd, Int.mul_assoc ((Q : Int) ^ K) ((Q : Int) ^ M) SB,
                    ← Int.mul_assoc (d : Int) ((Q : Int) ^ K) ((Q : Int) ^ M * SB)]
              rw [hL, hR] at hVarBound
              exact Int.le_of_mul_le_mul_left hVarBound hFactorPos
            have hPow1 : (p : Int) ^ D * X ≤ (Q : Int) ^ D * SB ^ d := by
              have hStep := int_pow_le_pow_left d
                (Int.mul_nonneg (Int.pow_nonneg (Int.natCast_nonneg p)) hSab0) hCore1
              rw [Int.mul_pow, Int.mul_pow, ← Int.pow_mul, ← Int.pow_mul] at hStep
              exact hStep
            have hPow2 : SB ^ M * (Q : Int) ^ D < SA ^ M * ((p + 1 : Nat) : Int) ^ D := by
              have hStep := int_pow_lt_pow_left M (Nat.succ_pos m')
                (Int.mul_nonneg hSB0 (Int.pow_nonneg (Int.natCast_nonneg Q))) hpNextGtI
              rw [Int.mul_pow, Int.mul_pow, ← Int.pow_mul, ← Int.pow_mul] at hStep
              rw [Nat.mul_comm d M] at hStep
              exact hStep
            have hComb : (p : Int) ^ D * X < ((p + 1 : Nat) : Int) ^ D * Y := by
              have hStep2 : (SB ^ M * (Q : Int) ^ D) * SB ^ K <
                  (SA ^ M * ((p + 1 : Nat) : Int) ^ D) * SB ^ K :=
                Int.mul_lt_mul_of_pos_right hPow2 (Int.pow_pos hSBpos)
              have hMid : (Q : Int) ^ D * SB ^ d = (SB ^ M * (Q : Int) ^ D) * SB ^ K := by
                rw [Int.pow_add SB M K, ← Int.mul_assoc, Int.mul_comm ((Q : Int) ^ D) (SB ^ M)]
              have hEnd : (SA ^ M * ((p + 1 : Nat) : Int) ^ D) * SB ^ K =
                  ((p + 1 : Nat) : Int) ^ D * Y := by
                dsimp only [Y]
                rw [Int.mul_comm (SA ^ M) (((p + 1 : Nat) : Int) ^ D), Int.mul_assoc]
              rw [← hMid, hEnd] at hStep2
              exact Int.lt_of_le_of_lt hPow1 hStep2
            have hx_ge : (D : Int) * (Y + 1) ≤ ((p + 1 : Nat) : Int) := by
              have hNat : D * (Y.toNat + 1) ≤ p + 1 :=
                Nat.le_trans (Nat.le_of_lt (Nat.lt_succ_self _)) (Nat.le_trans hP0le (Nat.le_succ p))
              rw [← hYeqN]
              exact_mod_cast hNat
            let x : Int := ((p + 1 : Nat) : Int)
            have hxPos : 0 < x := by dsimp only [x]; omega
            have hBern := int_bernoulli_ratio_bound D x (by dsimp only [x]; omega)
            have hxSub : x - 1 = (p : Int) := by dsimp only [x]; omega
            rw [hxSub] at hBern
            have hLin : x * Y ≤ (x - (D : Int)) * (Y + 1) := by
              rw [Int.sub_mul, Int.mul_add, Int.mul_one]
              omega
            have hxD_nn : 0 ≤ x ^ D := Int.pow_nonneg (Int.le_of_lt hxPos)
            have hChain1 : x * (x ^ D * Y) ≤ (x - (D : Int)) * x ^ D * (Y + 1) := by
              have hM := Int.mul_le_mul_of_nonneg_right hLin hxD_nn
              have hL : x * Y * x ^ D = x * (x ^ D * Y) := (mul3_swap x (x ^ D) Y).symm
              have hR : (x - (D : Int)) * (Y + 1) * x ^ D = (x - (D : Int)) * x ^ D * (Y + 1) := by
                rw [Int.mul_assoc (x - (D : Int)) (Y + 1) (x ^ D),
                    Int.mul_comm (Y + 1) (x ^ D),
                    ← Int.mul_assoc (x - (D : Int)) (x ^ D) (Y + 1)]
              rwa [hL, hR] at hM
            have hChain2 : (x - (D : Int)) * x ^ D * (Y + 1) ≤ x * ((p : Int) ^ D * (Y + 1)) := by
              have hM := Int.mul_le_mul_of_nonneg_right hBern (by omega : 0 ≤ Y + 1)
              rwa [Int.mul_assoc x ((p : Int) ^ D) (Y + 1)] at hM
            have hFinal : x ^ D * Y ≤ (p : Int) ^ D * (Y + 1) :=
              Int.le_of_mul_le_mul_left (Int.le_trans hChain1 hChain2) hxPos
            have hUpper : (p : Int) ^ D * (Y + 1) ≤ (p : Int) ^ D * X :=
              Int.mul_le_mul_of_nonneg_left hYltX (Int.pow_nonneg (Int.natCast_nonneg p))
            exact False.elim (Int.lt_irrefl _ (Int.lt_of_le_of_lt (Int.le_trans hFinal hUpper) hComb))

/-! ## Section 3.5: Global Discrete Green–Stokes Theorem & Concrete Calkin–Wilf Measure Zero -/

/-- Extended grid coefficient: equals `M i j` inside `[0, m) × [0, n)` and `0` outside. -/
def gridVal (M : Nat → Nat → Int) (m n i j : Nat) : Int :=
  if i < m ∧ j < n then M i j else 0

/-- Jump of `gridVal` across the horizontal edge `(i, j)` separating `(i, j-1)` and `(i, j)`. -/
def horizBoundaryJump (M : Nat → Nat → Int) (m n i j : Nat) : Int :=
  gridVal M m n i j - (if j = 0 then 0 else gridVal M m n i (j - 1))

/-- Jump of `gridVal` across the vertical edge `(i, j)` separating `(i-1, j)` and `(i, j)`. -/
def vertBoundaryJump (M : Nat → Nat → Int) (m n i j : Nat) : Int :=
  (if i = 0 then 0 else gridVal M m n (i - 1) j) - gridVal M m n i j

/-- Discrete summation by parts (1D Abel/Stokes formula) for `∑_{j=0}^{n-1} f(j) (y(j+1) - y(j))`. -/
private theorem discrete_abel_summation (n : Nat) (f y : Nat → Int) :
    sumFin n (fun j => f j * (y (j + 1) - y j)) =
      (if n = 0 then 0 else f (n - 1) * y n) -
      sumFin n (fun j => (f j - (if j = 0 then 0 else f (j - 1))) * y j) := by
  induction n with
  | zero =>
    simp [sumFin]
  | succ n ih =>
    cases n with
    | zero =>
      simp only [sumFin, Nat.add_sub_cancel, ↓reduceIte, Int.zero_add, Int.sub_zero,
                 Int.mul_sub]
      omega
    | succ k =>
      have hPrev : (k + 1) ≠ 0 := Nat.succ_ne_zero k
      have hCurr : (k + 1 + 1) ≠ 0 := Nat.succ_ne_zero (k + 1)
      have hSub1 : k + 1 - 1 = k := rfl
      have hSub2 : k + 1 + 1 - 1 = k + 1 := rfl
      change (sumFin (k + 1) (fun j => f j * (y (j + 1) - y j))) + f (k + 1) * (y (k + 1 + 1) - y (k + 1)) =
        (if k + 1 + 1 = 0 then 0 else f (k + 1 + 1 - 1) * y (k + 1 + 1)) -
        ((sumFin (k + 1) (fun j => (f j - (if j = 0 then 0 else f (j - 1))) * y j)) +
          (f (k + 1) - (if k + 1 = 0 then 0 else f (k + 1 - 1))) * y (k + 1))
      rw [ih]
      simp only [hPrev, hCurr, hSub1, hSub2, ↓reduceIte, Int.mul_sub, Int.sub_mul]
      omega

/-- **Theorem 1E (Global Discrete Green–Stokes Theorem on an Arbitrary `m × n` Grid):**
For any matrix `M : Nat → Nat → Int` and any coordinate arrays `xs, ys : Nat → Int`
(with cell widths `wx i = xs (i+1) - xs i`, `wy j = ys (j+1) - ys j`):
1. The total area sum equals the global boundary circulation of `α₁ = -y dx`, where every
   interior horizontal edge with `M(i,j) = M(i,j-1)` cancels identically to `0`.
2. The total area sum equals the global boundary circulation of `α₂ = x dy`, where every
   interior vertical edge with `M(i-1,j) = M(i,j)` cancels identically to `0`.
3. Both global boundary circulations are strictly equal (`α₁` ↔ `α₂`). -/
theorem thm_global_discrete_green_stokes
    (M : Nat → Nat → Int) (xs ys : Nat → Int) (m n : Nat) :
    let wx := fun i => xs (i + 1) - xs i
    let wy := fun j => ys (j + 1) - ys j
    let bdryAlpha1 := sumFin m (fun i => wx i *
      (sumFin n (fun j => horizBoundaryJump M m n i j * (-ys j)) +
       (if n = 0 then 0 else M i (n - 1) * ys n)))
    let bdryAlpha2 := sumFin n (fun j => wy j *
      (sumFin m (fun i => vertBoundaryJump M m n i j * xs i) +
       (if m = 0 then 0 else M (m - 1) j * xs m)))
    (riemannColumnSum M wx wy m n = bdryAlpha1) ∧
    (lebesgueLayerSum M wx wy m n = bdryAlpha2) ∧
    (bdryAlpha1 = bdryAlpha2) := by
  dsimp only
  have h1 : riemannColumnSum M (fun i => xs (i + 1) - xs i) (fun j => ys (j + 1) - ys j) m n =
      sumFin m (fun i => (xs (i + 1) - xs i) *
        (sumFin n (fun j => horizBoundaryJump M m n i j * (-ys j)) +
         (if n = 0 then 0 else M i (n - 1) * ys n))) := by
    unfold riemannColumnSum
    have hSumEq : ∀ i, i < m →
        sumFin n (fun j => M i j * (ys (j + 1) - ys j)) =
        sumFin n (fun j => horizBoundaryJump M m n i j * (-ys j)) +
          (if n = 0 then 0 else M i (n - 1) * ys n) := by
      intro i hi
      have hAbel := discrete_abel_summation n (fun j => M i j) ys
      have hGridEq : ∀ j, j < n →
          horizBoundaryJump M m n i j =
            M i j - (if j = 0 then 0 else M i (j - 1)) := by
        intro j hj
        unfold horizBoundaryJump gridVal
        have hij : i < m ∧ j < n := ⟨hi, hj⟩
        simp only [hij, and_self, ↓reduceIte]
        cases j with
        | zero => simp
        | succ k =>
          have hik : i < m ∧ k < n := ⟨hi, Nat.lt_of_succ_lt hj⟩
          simp [hik]
      have hNeg : sumFin n (fun j => horizBoundaryJump M m n i j * (-ys j)) =
          -sumFin n (fun j => (M i j - (if j = 0 then 0 else M i (j - 1))) * ys j) := by
        have hStep : ∀ k, k ≤ n →
            sumFin k (fun j => horizBoundaryJump M m n i j * (-ys j)) =
            -sumFin k (fun j => (M i j - (if j = 0 then 0 else M i (j - 1))) * ys j) := by
          intro k hk
          induction k with
          | zero => simp [sumFin]
          | succ k ih =>
            simp only [sumFin]
            rw [ih (Nat.le_of_succ_le hk), hGridEq k (Nat.lt_of_succ_le hk), Int.mul_neg]
            omega
        exact hStep n (Nat.le_refl n)
      rw [hAbel, hNeg]
      omega
    have hOuter : ∀ k, k ≤ m →
        sumFin k (fun i => (xs (i + 1) - xs i) * sumFin n (fun j => M i j * (ys (j + 1) - ys j))) =
        sumFin k (fun i => (xs (i + 1) - xs i) *
          (sumFin n (fun j => horizBoundaryJump M m n i j * (-ys j)) +
           (if n = 0 then 0 else M i (n - 1) * ys n))) := by
      intro k hk
      induction k with
      | zero => simp [sumFin]
      | succ k ih =>
        simp only [sumFin]
        rw [ih (Nat.le_of_succ_le hk), hSumEq k (Nat.lt_of_succ_le hk)]
    exact hOuter m (Nat.le_refl m)
  have h2 : lebesgueLayerSum M (fun i => xs (i + 1) - xs i) (fun j => ys (j + 1) - ys j) m n =
      sumFin n (fun j => (ys (j + 1) - ys j) *
        (sumFin m (fun i => vertBoundaryJump M m n i j * xs i) +
         (if m = 0 then 0 else M (m - 1) j * xs m))) := by
    unfold lebesgueLayerSum
    have hSumEq : ∀ j, j < n →
        sumFin m (fun i => M i j * (xs (i + 1) - xs i)) =
        sumFin m (fun i => vertBoundaryJump M m n i j * xs i) +
          (if m = 0 then 0 else M (m - 1) j * xs m) := by
      intro j hj
      have hAbel := discrete_abel_summation m (fun i => M i j) xs
      have hGridEq : ∀ i, i < m →
          vertBoundaryJump M m n i j =
            -(M i j - (if i = 0 then 0 else M (i - 1) j)) := by
        intro i hi
        unfold vertBoundaryJump gridVal
        have hij : i < m ∧ j < n := ⟨hi, hj⟩
        simp only [hij, and_self, ↓reduceIte]
        cases i with
        | zero => simp
        | succ k =>
          have hkj : k < m ∧ j < n := ⟨Nat.lt_of_succ_lt hi, hj⟩
          simp [hkj]
          omega
      have hNeg : sumFin m (fun i => vertBoundaryJump M m n i j * xs i) =
          -sumFin m (fun i => (M i j - (if i = 0 then 0 else M (i - 1) j)) * xs i) := by
        have hStep : ∀ k, k ≤ m →
            sumFin k (fun i => vertBoundaryJump M m n i j * xs i) =
            -sumFin k (fun i => (M i j - (if i = 0 then 0 else M (i - 1) j)) * xs i) := by
          intro k hk
          induction k with
          | zero => simp [sumFin]
          | succ k ih =>
            simp only [sumFin]
            rw [ih (Nat.le_of_succ_le hk), hGridEq k (Nat.lt_of_succ_le hk), Int.neg_mul]
            omega
        exact hStep m (Nat.le_refl m)
      rw [hAbel, hNeg]
      omega
    have hOuter : ∀ k, k ≤ n →
        sumFin k (fun j => (ys (j + 1) - ys j) * sumFin m (fun i => M i j * (xs (i + 1) - xs i))) =
        sumFin k (fun j => (ys (j + 1) - ys j) *
          (sumFin m (fun i => vertBoundaryJump M m n i j * xs i) +
           (if m = 0 then 0 else M (m - 1) j * xs m))) := by
      intro k hk
      induction k with
      | zero => simp [sumFin]
      | succ k ih =>
        simp only [sumFin]
        rw [ih (Nat.le_of_succ_le hk), hSumEq k (Nat.lt_of_succ_le hk)]
    exact hOuter n (Nat.le_refl n)
  have hFubini := thm_fubini_riemann_lebesgue_duality M
    (fun i => xs (i + 1) - xs i) (fun j => ys (j + 1) - ys j) m n
  exact ⟨h1, h2, by rw [← h1, hFubini, h2]⟩

/-- Constructive Calkin–Wilf enumeration of positive rationals `ℚ₊` (1-based heap indexing:
`0 ↦ (1, 1)`, left child `(p, p + q)`, right child `(p + q, q)`). -/
def calkinWilf : Nat → Nat × Nat
  | 0 => (1, 1)
  | n + 1 =>
    let parent := calkinWilf (n / 2)
    if n % 2 = 0 then (parent.1, parent.1 + parent.2)
    else (parent.1 + parent.2, parent.2)
termination_by n => n
decreasing_by omega

/-- Every Calkin–Wilf node has strictly positive numerator and denominator. -/
theorem calkinWilf_pos (k : Nat) :
    0 < (calkinWilf k).1 ∧ 0 < (calkinWilf k).2 := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    cases k with
    | zero =>
      simp [calkinWilf]
    | succ n =>
      have hPar := ih (n / 2) (by omega)
      unfold calkinWilf
      dsimp only
      by_cases h : n % 2 = 0
      · simp only [h, ↓reduceIte]
        exact ⟨hPar.1, Nat.add_pos_left hPar.1 _⟩
      · simp only [h, ↓reduceIte]
        exact ⟨Nat.add_pos_left hPar.1 _, hPar.2⟩

/-- Every Calkin–Wilf node is in lowest terms (`gcd(p_k, q_k) = 1`). -/
theorem calkinWilf_coprime (k : Nat) :
    Nat.gcd (calkinWilf k).1 (calkinWilf k).2 = 1 := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    cases k with
    | zero =>
      simp [calkinWilf]
    | succ n =>
      have hPar := ih (n / 2) (by omega)
      unfold calkinWilf
      dsimp only
      by_cases h : n % 2 = 0
      · simp only [h, ↓reduceIte]
        rw [Nat.gcd_comm, Nat.add_comm, Nat.gcd_add_self_left, Nat.gcd_comm]
        exact hPar
      · simp only [h, ↓reduceIte]
        rw [Nat.gcd_add_self_left]
        exact hPar

/-- Cross-multiplied rational interval containment `pL/qL ≤ p/q ≤ pR/qR` (for positive denominators). -/
def ratBracketContains (pL qL p q pR qR : Int) : Prop :=
  pL * q ≤ p * qL ∧ p * qR ≤ pR * q

/-- **Theorem 2C (Concrete Graded Measure Zero for the Calkin–Wilf Enumeration of `ℚ₊`):**
For every precision `N > 0` and every node index `k : Nat`, let `x_k = p_k / q_k = calkinWilf k`
and define the symmetric covering interval `I_k(N) = [x_k - 1/(N·2^{k+2}), x_k + 1/(N·2^{k+2})]`
(with exact width `1/(N·2^{k+1})`). Then:
1. Every node is strictly positive and reduced (`gcd(p_k, q_k) = 1`).
2. Every node `x_k` lies inside its covering bracket `I_k(N)` (cross-multiplied, zero division).
3. For every finite horizon `K`, the total width of `{I_0(N), …, I_{K-1}(N)}` is strictly less
   than `1 / N` (`N * dyadicCoverSum K < N * 2^K`). -/
theorem thm_calkin_wilf_rationals_graded_measure_zero
    (N K k : Nat) (hN : 0 < N) :
    let node := calkinWilf k
    let p : Int := node.1
    let q : Int := node.2
    let halfDen : Int := (N : Int) * (2 ^ (k + 2) : Nat)
    let pL : Int := p * halfDen - q
    let pR : Int := p * halfDen + q
    let qEnd : Int := q * halfDen
    (0 < node.1 ∧ 0 < node.2 ∧ Nat.gcd node.1 node.2 = 1) ∧
    ratBracketContains pL qEnd p q pR qEnd ∧
    (N * dyadicCoverSum K < N * 2 ^ K) := by
  have hPos := calkinWilf_pos k
  have hGcd := calkinWilf_coprime k
  have hZero := (dyadic_cover_lt_inv K N hN).2
  refine ⟨⟨hPos.1, hPos.2, hGcd⟩, ?_, hZero⟩
  unfold ratBracketContains
  have hqNonneg : (0 : Int) ≤ ((calkinWilf k).2 : Int) * ((calkinWilf k).2 : Int) :=
    Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have hL : (((calkinWilf k).1 : Int) * ((N : Int) * (2 ^ (k + 2) : Nat)) - ((calkinWilf k).2 : Int)) *
      ((calkinWilf k).2 : Int) =
      ((calkinWilf k).1 : Int) * (((calkinWilf k).2 : Int) * ((N : Int) * (2 ^ (k + 2) : Nat))) -
      ((calkinWilf k).2 : Int) * ((calkinWilf k).2 : Int) := by
    rw [Int.sub_mul]
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have hR : (((calkinWilf k).1 : Int) * ((N : Int) * (2 ^ (k + 2) : Nat)) + ((calkinWilf k).2 : Int)) *
      ((calkinWilf k).2 : Int) =
      ((calkinWilf k).1 : Int) * (((calkinWilf k).2 : Int) * ((N : Int) * (2 ^ (k + 2) : Nat))) +
      ((calkinWilf k).2 : Int) * ((calkinWilf k).2 : Int) := by
    rw [Int.add_mul]
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  constructor
  · rw [hL]
    omega
  · rw [hR]
    omega

/-! ## Section 4: Unified Umbrella Theorem (`Theorem 42`) -/

/-- **Theorem 42 (Constructive Jordan–Lebesgue Measure as a 2D Stokes Potential on `SL₂(ℤ) × SL₂(ℤ)`):**
Bundles all three target theorems in one zero-choice, zero-`sorryAx`, zero-Mathlib declaration. -/
theorem thm42_constructive_jordan_lebesgue_stokes_measure
    (M : Nat → Nat → Int) (wx wy a b w : Nat → Int) (m n : Nat)
    (xL xR yL yR x0 y0 : Int) (pts : List (Int × Int))
    (pL qL pR qR rL sL rR sR : Int)
    (K N : Nat) (hN : 0 < N)
    (e1 e2 : Nat) (α β : Int) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    -- 1. Discrete Fubini-Stokes duality & exact gauge coboundary:
    (riemannColumnSum M wx wy m n = lebesgueLayerSum M wx wy m n) ∧
    (stokesForm1Circulation xL xR yL yR = plaquetteArea xL xR yL yR ∧
     stokesForm2Circulation xL xR yL yR = plaquetteArea xL xR yL yR ∧
     exactDiffLoopSum x0 y0 x0 y0 pts = 0) ∧
    (let medX := sternBrocotMediant pL qL pR qR
     projIntervalWronskian pL qL medX.1 medX.2 * qR +
     projIntervalWronskian medX.1 medX.2 pR qR * qL =
     projIntervalWronskian pL qL pR qR * medX.2) ∧
    -- 2. Constructive graded measure zero contraction module:
    (N * dyadicCoverSum K < N * 2 ^ K) ∧
    -- 3. Exact Lagrange-Cauchy-Schwarz, Chebyshev, and Young-Legendre identities:
    (sumFin n (fun i => w i * (a i * a i)) * sumFin n (fun i => w i * (b i * b i)) -
     sumFin n (fun i => w i * (a i * b i)) * sumFin n (fun i => w i * (a i * b i)) =
     sumPairsLt n (fun i j => w i * w j * ((a i * b j - a j * b i) * (a i * b j - a j * b i)))) ∧
    (sumFin n w * sumFin n (fun i => w i * (a i * b i)) -
     sumFin n (fun i => w i * a i) * sumFin n (fun i => w i * b i) =
     sumPairsLt n (fun i j => w i * w j * ((a i - a j) * (b i - b j)))) ∧
    (((e1 + e2 : Nat) : Int) * (α ^ e1 * β ^ e2) ≤
     (e1 : Int) * α ^ (e1 + e2) + (e2 : Int) * β ^ (e1 + e2)) := by
  have hStokes := thm_stokes_gauge_coboundary_exact xL xR yL yR 0 0 0 0 x0 y0 pts
  have hSub := (thm_stern_brocot_plaquette_subdivision_additivity pL qL pR qR rL sL rR sR).1
  have hZero := (dyadic_cover_lt_inv K N hN).2
  exact ⟨
    thm_fubini_riemann_lebesgue_duality M wx wy m n,
    ⟨hStokes.1, hStokes.2.1, hStokes.2.2.2⟩,
    hSub,
    hZero,
    thm_weighted_lagrange_cauchy_schwarz_identity n w a b,
    thm_weighted_chebyshev_identity n w a b,
    thm_integer_young_inequality e1 e2 α β hα hβ
  ⟩

end RotatorCalculusPaper
