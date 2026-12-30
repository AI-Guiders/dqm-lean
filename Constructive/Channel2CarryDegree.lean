import AxiomGuard

/-!
  Channel2CarryDegree.lean — Exact Degree, Preimage Count & Linear Collapse of Channel-2 Carry
  ============================================================================================
  Contour 1A (Pure Constructive Mathematics):
  0 external dependencies (no Mathlib), 0 Classical.choice, 0 sorryAx, AxiomGuard clean.

  Proves the exact algebraic statement separating the non-smooth Channel-2 carry (`⌊·/512⌋`)
  from any smooth low-degree polynomial surrogate on `{0, 256}^k ⊂ Z_512^k`:

    1. **Exact Monomial Representation (`carryInd_eq_prod`):**
       For any `xs : List Bool`, the Channel-2 carry indicator equals the single
       maximal-degree monomial `∏ (boolToInt x_i)`.
    2. **Exact Preimage Counting (`carry_preimages_count`):**
       For any `k : Nat`, among all `2^k` Boolean assignments, exactly `1` yields `carry = 1`
       and exactly `2^k - 1` yield `carry = 0` (`k = 3 ⇒ 7`).
    3. **Exact Degree Lower Bounds (`no_deg_lt_2_for_k2`, `no_deg_lt_3_for_k3`):**
       By the alternating sum over `{0, 1}^k`, NO polynomial of degree `< 2` represents
       `k = 2` carry, and NO polynomial of degree `≤ 2` (linear OR quadratic!) represents
       `k = 3` carry.
    4. **Exact Collapse on Symmetric UNSAT `3-SAT` (`unsat_k3_linear_constant_vs_defect_one`):**
       For all 8 assignments `(x0, x1, x2) ∈ {0, 1}³`, the exact Channel-2 defect sum over
       all 8 clauses equals `1` (strictly `≠ 0`, UNSAT), while the carry-dropped linear sum
       equals `1024` identically (zero distinguishing power).
-/

namespace RotatorCalculusPaper.Channel2CarryDegree

/-- Embed a Boolean falsity bit (`true` = `256` = False literal, `false` = `0` = True literal) into `Int`. -/
def b2i (b : Bool) : Int :=
  if b then 1 else 0

/-- Exact `k`-clause Channel-2 carry indicator: `1` iff every literal is `true` (`256`). -/
def carryInd : List Bool → Int
  | [] => 1
  | b :: rest => if b then carryInd rest else 0

/-- Product of integer list. -/
def prodInt : List Int → Int
  | [] => 1
  | x :: rest => x * prodInt rest

/-- **Theorem C2-1 (Exact Monomial Identity `carryInd xs = ∏ x_i`)**:
For every width `k = xs.length`, the Channel-2 carry indicator equals the single
full-degree multilinear monomial `x₁ · x₂ · ... · xₖ`. -/
theorem carryInd_eq_prod (xs : List Bool) :
    carryInd xs = prodInt (xs.map b2i) := by
  induction xs with
  | nil => rfl
  | cons b rest ih =>
    cases b with
    | false =>
      dsimp [carryInd, List.map, b2i, prodInt]
      rw [Int.zero_mul]
    | true =>
      dsimp [carryInd, List.map, b2i, prodInt]
      rw [Int.one_mul, ih]

/-- Enumerate all `2^k` Boolean lists of length `k`. -/
def allBoolLists : Nat → List (List Bool)
  | 0 => [[]]
  | k + 1 =>
    let prev := allBoolLists k
    prev.map (fun xs => false :: xs) ++ prev.map (fun xs => true :: xs)

/-- Count entries with `carryInd = 1` in a list of Boolean assignments. -/
def countCarryOne : List (List Bool) → Nat
  | [] => 0
  | xs :: rest => (if carryInd xs = 1 then 1 else 0) + countCarryOne rest

/-- Count entries with `carryInd = 0` in a list of Boolean assignments. -/
def countCarryZero : List (List Bool) → Nat
  | [] => 0
  | xs :: rest => (if carryInd xs = 0 then 1 else 0) + countCarryZero rest

theorem countCarryOne_map_false (xss : List (List Bool)) :
    countCarryOne (xss.map (fun xs => false :: xs)) = 0 := by
  induction xss with
  | nil => rfl
  | cons xs rest ih =>
    dsimp [List.map, countCarryOne, carryInd]
    omega

theorem countCarryOne_map_true (xss : List (List Bool)) :
    countCarryOne (xss.map (fun xs => true :: xs)) = countCarryOne xss := by
  induction xss with
  | nil => rfl
  | cons xs rest ih =>
    dsimp [List.map, countCarryOne, carryInd]
    rw [ih]
    rfl

theorem countCarryOne_append (a b : List (List Bool)) :
    countCarryOne (a ++ b) = countCarryOne a + countCarryOne b := by
  induction a with
  | nil => dsimp [countCarryOne]; omega
  | cons xs rest ih =>
    dsimp [countCarryOne]
    rw [ih]
    omega

theorem countCarryZero_append (a b : List (List Bool)) :
    countCarryZero (a ++ b) = countCarryZero a + countCarryZero b := by
  induction a with
  | nil => dsimp [countCarryZero]; omega
  | cons xs rest ih =>
    dsimp [countCarryZero]
    rw [ih]
    omega

theorem countCarryOne_plus_zero (xss : List (List Bool)) :
    countCarryOne xss + countCarryZero xss = xss.length := by
  induction xss with
  | nil => rfl
  | cons xs rest ih =>
    have hb : carryInd xs = 0 ∨ carryInd xs = 1 := by
      induction xs with
      | nil => right; rfl
      | cons b tl iht =>
        cases b with
        | false => left; rfl
        | true => dsimp [carryInd]; exact iht
    dsimp [countCarryOne, countCarryZero, List.length]
    rcases hb with h0 | h1
    · rw [h0]; dsimp; omega
    · rw [h1]; dsimp; omega

theorem allBoolLists_length (k : Nat) :
    (allBoolLists k).length = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ n ih =>
    dsimp [allBoolLists]
    rw [List.length_append, List.length_map, List.length_map, ih, Nat.pow_succ]
    omega

/-- **Theorem C2-2 (Exact Preimage Counts: `1` Violating, `2^k - 1` Satisfying)**:
For every clause width `k : Nat`, exactly `1` assignment gives `carry = 1` and
exactly `2^k - 1` assignments satisfy `carry = 0` (`k = 3 ⇒ 7`). -/
theorem carry_preimages_count (k : Nat) :
    countCarryOne (allBoolLists k) = 1 ∧
    countCarryZero (allBoolLists k) = 2 ^ k - 1 := by
  have h1 : countCarryOne (allBoolLists k) = 1 := by
    induction k with
    | zero => decide
    | succ n ih =>
      dsimp [allBoolLists]
      rw [countCarryOne_append, countCarryOne_map_false, countCarryOne_map_true, ih]
  have hsum := countCarryOne_plus_zero (allBoolLists k)
  rw [h1, allBoolLists_length] at hsum
  exact ⟨h1, by omega⟩

/-- Alternating sum over `{0, 1}^2`: `f(0,0) - f(1,0) - f(0,1) + f(1,1)`. -/
def altSum2 (f : Int → Int → Int) : Int :=
  f 0 0 - f 1 0 - f 0 1 + f 1 1

/-- Alternating sum over `{0, 1}^3`. -/
def altSum3 (f : Int → Int → Int → Int) : Int :=
  f 0 0 0 - f 1 0 0 - f 0 1 0 - f 0 0 1 +
  f 1 1 0 + f 1 0 1 + f 0 1 1 - f 1 1 1

/-- **Theorem C2-3 (`k = 2` Carry Has Exact Degree `2` — No Affine Function Represents It)**:
For all affine coefficients `a0, a1, a2 : Int`, the alternating sum of
`a0 + a1*x1 + a2*x2` over `{0, 1}²` is `0`, whereas for `x1*x2` it is `1 ≠ 0`. -/
theorem no_deg_lt_2_for_k2 (a0 a1 a2 : Int) :
    let affine := fun x1 x2 => a0 + a1 * x1 + a2 * x2
    let carry2 := fun x1 x2 => x1 * x2;
    altSum2 affine = 0 ∧ altSum2 carry2 = 1 ∧
    ¬ (∀ x1 x2, (x1 = 0 ∨ x1 = 1) → (x2 = 0 ∨ x2 = 1) → affine x1 x2 = carry2 x1 x2) := by
  dsimp only [altSum2]
  refine ⟨by simp only [Int.mul_zero, Int.mul_one]; omega, by decide, ?_⟩
  intro heq
  have h00 := heq 0 0 (Or.inl rfl) (Or.inl rfl)
  have h10 := heq 1 0 (Or.inr rfl) (Or.inl rfl)
  have h01 := heq 0 1 (Or.inl rfl) (Or.inr rfl)
  have h11 := heq 1 1 (Or.inr rfl) (Or.inr rfl)
  simp only [Int.mul_zero, Int.mul_one] at h00 h10 h01 h11
  omega

/-- **Theorem C2-4 (`k = 3` Carry Has Exact Degree `3` — No Quadratic/Linear Function Represents It)**:
For all degree-`≤ 2` coefficients `a0, a1, a2, a3, a12, a13, a23 : Int`, the alternating sum
over `{0, 1}³` is `0`, whereas for `x1*x2*x3` it is `-1 ≠ 0`. -/
theorem no_deg_lt_3_for_k3 (a0 a1 a2 a3 a12 a13 a23 : Int) :
    let quad := fun x1 x2 x3 =>
      a0 + a1 * x1 + a2 * x2 + a3 * x3 + a12 * (x1 * x2) + a13 * (x1 * x3) + a23 * (x2 * x3)
    let carry3 := fun x1 x2 x3 => x1 * x2 * x3;
    altSum3 quad = 0 ∧ altSum3 carry3 = -1 ∧
    ¬ (∀ x1 x2 x3, (x1 = 0 ∨ x1 = 1) → (x2 = 0 ∨ x2 = 1) → (x3 = 0 ∨ x3 = 1) →
        quad x1 x2 x3 = carry3 x1 x2 x3) := by
  dsimp only [altSum3]
  refine ⟨by simp only [Int.mul_zero, Int.mul_one]; omega, by decide, ?_⟩
  intro heq
  have h000 := heq 0 0 0 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
  have h100 := heq 1 0 0 (Or.inr rfl) (Or.inl rfl) (Or.inl rfl)
  have h010 := heq 0 1 0 (Or.inl rfl) (Or.inr rfl) (Or.inl rfl)
  have h001 := heq 0 0 1 (Or.inl rfl) (Or.inl rfl) (Or.inr rfl)
  have h110 := heq 1 1 0 (Or.inr rfl) (Or.inr rfl) (Or.inl rfl)
  have h101 := heq 1 0 1 (Or.inr rfl) (Or.inl rfl) (Or.inr rfl)
  have h011 := heq 0 1 1 (Or.inl rfl) (Or.inr rfl) (Or.inr rfl)
  have h111 := heq 1 1 1 (Or.inr rfl) (Or.inr rfl) (Or.inr rfl)
  simp only [Int.mul_zero, Int.mul_one] at h000 h100 h010 h001 h110 h101 h011 h111
  omega

/-- Cosine projection on `{0, 256}` poles (`false` → True, +128; `true` → False, -128). -/
def cProj (b : Bool) : Int :=
  if b then -128 else 128

/-- Linear (carry-dropped) contribution of a 3-clause `(b0, b1, b2)`. -/
def linClause3 (b0 b1 b2 : Bool) : Int :=
  128 - (cProj b0 + cProj b1 + cProj b2)

/-- XOR of two Booleans (negated literal check). -/
def litFail (assignVal clausePos : Bool) : Bool :=
  if clausePos then !assignVal else assignVal

/-- Exact 3-clause UNSAT check: defect sum `= 1`, carry-dropped linear sum `= 1024` for all 8 assignments. -/
theorem unsat_k3_linear_constant_vs_defect_one (x0 x1 x2 : Bool) :
    let clauses : List (Bool × Bool × Bool) :=
      [(false, false, false), (false, false, true), (false, true, false), (false, true, true),
       (true, false, false),  (true, false, true),  (true, true, false),  (true, true, true)]
    let defectSum := clauses.foldl
      (fun acc c => acc + carryInd [litFail x0 c.1, litFail x1 c.2.1, litFail x2 c.2.2]) 0
    let linearSum := clauses.foldl
      (fun acc c => acc + linClause3 (litFail x0 c.1) (litFail x1 c.2.1) (litFail x2 c.2.2)) 0;
    defectSum = 1 ∧ linearSum = 1024 := by
  cases x0 <;> cases x1 <;> cases x2 <;> decide

/-- **Generalized `k`-dimensional hypercube alternating sum** (finite difference `Δ₁⋯Δₖ f` over `{0, 1}^k`). -/
def altSumK : Nat → (List Bool → Int) → Int
  | 0, f => f []
  | k + 1, f => altSumK k (fun xs => f (false :: xs)) - altSumK k (fun xs => f (true :: xs))

theorem altSumK_add (k : Nat) (f g : List Bool → Int) :
    altSumK k (fun xs => f xs + g xs) = altSumK k f + altSumK k g := by
  induction k generalizing f g with
  | zero => rfl
  | succ n ih =>
    dsimp [altSumK]
    rw [ih, ih]
    omega

theorem altSumK_zero (k : Nat) :
    altSumK k (fun _ => 0) = 0 := by
  induction k with
  | zero => rfl
  | succ n ih =>
    dsimp [altSumK]
    rw [ih]
    omega

/-- **Theorem C2-6 (`altSumK` of `carryInd` Equals `(-1)^k` for ALL `k : Nat`)**. -/
theorem altSumK_carryInd (k : Nat) :
    altSumK k carryInd = (-1 : Int) ^ k := by
  induction k with
  | zero => rfl
  | succ n ih =>
    dsimp [altSumK]
    have h0 : altSumK n (fun xs => carryInd (false :: xs)) = 0 := by
      dsimp [carryInd]
      exact altSumK_zero n
    have h1 : altSumK n (fun xs => carryInd (true :: xs)) = altSumK n carryInd := by
      rfl
    rw [h0, h1, ih, Int.pow_succ]
    omega

/-- Helper: `(-1)^k ≠ 0` for all `k : Nat`. -/
theorem neg_one_pow_ne_zero (k : Nat) : (-1 : Int) ^ k ≠ 0 := by
  induction k with
  | zero => decide
  | succ n ih =>
    rw [Int.pow_succ]
    intro h
    rcases Int.mul_eq_zero.mp h with h1 | h2
    · exact ih h1
    · omega

/-- **Theorem C2-7 (Exact Vanishing on Any Function Independent of Coordinate `i < k`)**:
Every monomial of degree `< k` omits at least one variable `x_i`, so its `k`-dimensional
alternating sum vanishes identically. -/
theorem altSumK_zero_of_indep_head (k : Nat) (f : List Bool → Int) :
    (∀ xs, f (false :: xs) = f (true :: xs)) →
    altSumK (k + 1) f = 0 := by
  intro hind
  dsimp [altSumK]
  have heq : (fun xs => f (false :: xs)) = (fun xs => f (true :: xs)) := funext hind
  rw [heq]
  omega

theorem altSumK_zero_of_indep_at (k i : Nat) (f : List Bool → Int) :
    i < k →
    (∀ pre suf, pre.length = i → f (pre ++ false :: suf) = f (pre ++ true :: suf)) →
    altSumK k f = 0 := by
  induction k generalizing i f with
  | zero => intro hi; exact absurd hi (Nat.not_lt_zero i)
  | succ n ih =>
    intro hi hind
    cases i with
    | zero =>
      exact altSumK_zero_of_indep_head n f (fun xs => hind [] xs rfl)
    | succ j =>
      have hj : j < n := Nat.lt_of_succ_lt_succ hi
      have h0 : altSumK n (fun xs => f (false :: xs)) = 0 :=
        ih j (fun xs => f (false :: xs)) hj (fun pre suf hp =>
          hind (false :: pre) suf (by dsimp [List.length]; omega))
      have h1 : altSumK n (fun xs => f (true :: xs)) = 0 :=
        ih j (fun xs => f (true :: xs)) hj (fun pre suf hp =>
          hind (true :: pre) suf (by dsimp [List.length]; omega))
      dsimp [altSumK]
      rw [h0, h1]
      omega

/-- **Theorem C2-8 (All-`k` Degree Lower Bound: `deg < k` Cannot Represent Channel-2 Carry)**:
For EVERY width `k : Nat`, ANY function `p : List Bool → Int` with `altSumK k p = 0`
(in particular, ANY finite sum of monomials each missing at least one coordinate `i < k`)
MUST disagree with `carryInd` on `{0, 1}^k`. -/
theorem no_deg_lt_k_general (k : Nat) (p : List Bool → Int) :
    altSumK k p = 0 → p ≠ carryInd := by
  intro hp heq
  apply neg_one_pow_ne_zero k
  rw [← altSumK_carryInd k, ← heq, hp]

#print axioms carryInd_eq_prod
#print axioms carry_preimages_count
#print axioms no_deg_lt_2_for_k2
#print axioms no_deg_lt_3_for_k3
#print axioms unsat_k3_linear_constant_vs_defect_one
#print axioms altSumK_carryInd
#print axioms altSumK_zero_of_indep_at
#print axioms no_deg_lt_k_general

end RotatorCalculusPaper.Channel2CarryDegree
