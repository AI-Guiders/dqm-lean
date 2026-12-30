import AxiomGuard
import Channel2CarryDegree

/-!
  BooleanWorldline.lean — Lexicographic Boolean World Line & `altSumK` Walsh Identity
  ====================================================================================
  Contour 1A (Pure Constructive Mathematics):
  0 external dependencies (no Mathlib), 0 Classical.choice, 0 sorryAx, AxiomGuard clean.

  Formalizes the table-free world-line representation of any Boolean function
  `f : List Bool → Int` along axial ticks `t = 0, 1, ..., 2^k - 1`:

    * `bitsOf k t`          — exact `k`-bit lexicographic (big-endian) encoding of tick `t`.
    * `popcount xs`         — exact Hamming weight (number of `true` bits).
    * `worldlineAltSum k f` — `∑_{t=0}^{2^k - 1} (-1)^popcount(bitsOf k t) * f(bitsOf k t)`.
    * **Theorem W1 (`altSumK_eq_worldlineAltSum`):**
      For ALL `k : Nat` and ALL `f : List Bool → Int`, the hypercube differential `altSumK`
      from `Channel2CarryDegree.lean` equals the parity-weighted sum along the world line.
    * **Corollary W2 (`worldline_carryInd_eq_neg_one_pow`):**
      `worldlineAltSum k carryInd = (-1)^k` for all `k : Nat`.
    * **Corollary W3 (`worldline_no_deg_lt_k`):**
      Any function with `worldlineAltSum k p = 0` (e.g. any degree `< k` polynomial) cannot
      agree with `carryInd` on the `2^k`-tick world line.
-/

namespace RotatorCalculusPaper.BooleanWorldline

open RotatorCalculusPaper.Channel2CarryDegree

/-- Exact `k`-bit big-endian (lexicographic) binary encoding of `t` (`0 ≤ t < 2^k`). -/
def bitsOf : Nat → Nat → List Bool
  | 0, _ => []
  | k + 1, t =>
    let half := 2 ^ k
    if t < half then false :: bitsOf k t
    else true :: bitsOf k (t - half)

/-- Hamming weight (number of `true` bits). -/
def popcount : List Bool → Nat
  | [] => 0
  | false :: rest => popcount rest
  | true :: rest => 1 + popcount rest

/-- Parity sign `(-1)^popcount(xs)`. -/
def paritySign (xs : List Bool) : Int :=
  (-1 : Int) ^ popcount xs

theorem paritySign_cons_false (xs : List Bool) :
    paritySign (false :: xs) = paritySign xs := rfl

theorem paritySign_cons_true (xs : List Bool) :
    paritySign (true :: xs) = -paritySign xs := by
  unfold paritySign
  change (-1 : Int) ^ (1 + popcount xs) = -((-1 : Int) ^ popcount xs)
  rw [Nat.add_comm, Int.pow_succ]
  omega

/-- Finite sum `∑_{t = start}^{start + count - 1} g t`. -/
def sumRange (start : Nat) : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, g => g start + sumRange (start + 1) n g

theorem sumRange_add (start m n : Nat) (g : Nat → Int) :
    sumRange start (m + n) g = sumRange start m g + sumRange (start + m) n g := by
  induction m generalizing start with
  | zero =>
    dsimp [sumRange]
    rw [Nat.zero_add]
    omega
  | succ k ih =>
    have h1 : k + 1 + n = (k + n) + 1 := by omega
    rw [h1]
    dsimp [sumRange]
    rw [ih (start + 1)]
    have h2 : start + 1 + k = start + (k + 1) := by omega
    rw [h2]
    omega

theorem sumRange_shift (offset start n : Nat) (g : Nat → Int) :
    sumRange (start + offset) n g = sumRange start n (fun t => g (t + offset)) := by
  induction n generalizing start with
  | zero => rfl
  | succ k ih =>
    dsimp [sumRange]
    have h : start + offset + 1 = (start + 1) + offset := by omega
    rw [h, ih (start + 1)]

theorem sumRange_congr (start n : Nat) (g1 g2 : Nat → Int) :
    (∀ t, start ≤ t → t < start + n → g1 t = g2 t) →
    sumRange start n g1 = sumRange start n g2 := by
  induction n generalizing start with
  | zero => intro _; rfl
  | succ k ih =>
    intro h
    dsimp [sumRange]
    have h0 := h start (Nat.le_refl start) (by omega)
    have hr := ih (start + 1) (fun t ht1 ht2 => h t (by omega) (by omega))
    rw [h0, hr]

theorem sumRange_neg (start n : Nat) (g : Nat → Int) :
    sumRange start n (fun t => -g t) = -sumRange start n g := by
  induction n generalizing start with
  | zero => rfl
  | succ k ih =>
    dsimp [sumRange]
    rw [ih (start + 1)]
    omega

/-- Parity-weighted sum along the lexicographic Boolean world line `t = 0..2^k - 1`. -/
def worldlineAltSum (k : Nat) (f : List Bool → Int) : Int :=
  sumRange 0 (2 ^ k) (fun t => paritySign (bitsOf k t) * f (bitsOf k t))

/-- **Theorem W1 (`altSumK` Equals the Parity-Weighted World-Line Sum for ALL `k : Nat`)**. -/
theorem altSumK_eq_worldlineAltSum (k : Nat) (f : List Bool → Int) :
    altSumK k f = worldlineAltSum k f := by
  induction k generalizing f with
  | zero =>
    unfold altSumK worldlineAltSum bitsOf paritySign popcount
    rw [Nat.pow_zero]
    dsimp only [sumRange]
    rw [Int.pow_zero, Int.one_mul, Int.add_zero]
  | succ n ih =>
    unfold worldlineAltSum
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by
      rw [Nat.pow_succ]; omega
    rw [hpow, sumRange_add, Nat.zero_add]
    have hlo :
        sumRange 0 (2 ^ n) (fun t => paritySign (bitsOf (n + 1) t) * f (bitsOf (n + 1) t)) =
        worldlineAltSum n (fun xs => f (false :: xs)) := by
      unfold worldlineAltSum
      refine sumRange_congr 0 (2 ^ n) _ _ (fun t _ ht => ?_)
      have hlt : t < 2 ^ n := by omega
      dsimp only [bitsOf]
      rw [ite_eq_left hlt, paritySign_cons_false]
    have hhi :
        sumRange (2 ^ n) (2 ^ n) (fun t => paritySign (bitsOf (n + 1) t) * f (bitsOf (n + 1) t)) =
        -worldlineAltSum n (fun xs => f (true :: xs)) := by
      have hsh := sumRange_shift (2 ^ n) 0 (2 ^ n)
        (fun t => paritySign (bitsOf (n + 1) t) * f (bitsOf (n + 1) t))
      rw [Nat.zero_add] at hsh
      rw [hsh]
      unfold worldlineAltSum
      rw [← sumRange_neg]
      refine sumRange_congr 0 (2 ^ n) _ _ (fun t _ _ => ?_)
      have hge : ¬ (t + 2 ^ n < 2 ^ n) := by omega
      have hsub : t + 2 ^ n - 2 ^ n = t := by omega
      dsimp only [bitsOf]
      rw [ite_eq_right hge, hsub, paritySign_cons_true, Int.neg_mul]
    rw [hlo, hhi, ← ih (fun xs => f (false :: xs)), ← ih (fun xs => f (true :: xs))]
    dsimp [altSumK]
    omega

/-- **Corollary W2 (Exact World-Line Signature of Channel-2 Carry for ALL `k : Nat`)**. -/
theorem worldline_carryInd_eq_neg_one_pow (k : Nat) :
    worldlineAltSum k carryInd = (-1 : Int) ^ k := by
  rw [← altSumK_eq_worldlineAltSum, altSumK_carryInd]

/-- **Corollary W3 (All-`k` Degree Lower Bound Along the World Line)**. -/
theorem worldline_no_deg_lt_k (k : Nat) (p : List Bool → Int) :
    worldlineAltSum k p = 0 → p ≠ carryInd := by
  intro hp
  rw [← altSumK_eq_worldlineAltSum] at hp
  exact no_deg_lt_k_general k p hp

#print axioms altSumK_eq_worldlineAltSum
#print axioms worldline_carryInd_eq_neg_one_pow
#print axioms worldline_no_deg_lt_k

end RotatorCalculusPaper.BooleanWorldline
