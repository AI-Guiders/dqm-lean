import AxiomGuard
import BooleanWorldline

/-!
  ZhegalkinWorldline.lean — Zhegalkin (ANF / 𝔽₂) Top Coefficient Along the Boolean World Line
  ===========================================================================================
  Contour 1A (Pure Constructive Mathematics):
  0 external dependencies (no Mathlib), 0 Classical.choice, 0 sorryAx, AxiomGuard clean.

  Connects Zhegalkin polynomials (Algebraic Normal Form over 𝔽₂) directly to the two channels
  of `Z_512` and to `BooleanWorldline.worldlineAltSum`:
    * Channel 1 (`+ mod 512` on `{0, 256}`) = XOR (`⊕`, Zhegalkin addition).
    * Channel 2 (`carryInd` on `{0, 256}^k`) = AND (`·`, Zhegalkin monomial `∏ x_i`).

  Main exact identities (all `k : Nat`, 0 `Classical.choice`, 0 `sorryAx`):
    1. **Sign-Erasure Mod 2 (`altSum_mod2_eq_rawSum_mod2`):**
       Since `(-1)^p ≡ 1 (mod 2)`, `worldlineAltSum k f % 2 = worldlineSum k f % 2`.
       Thus the top Zhegalkin coefficient `a_{1..k}(f)` is simply the parity of `∑ f(bin(t))`
       along the `2^k`-tick world line!
    2. **Channel-2 Carry Has Top Zhegalkin Coefficient `1` (`zhegalkinTop_carryInd`):**
       `worldlineSum k carryInd % 2 = 1` for every `k : Nat`.
    3. **Degree `< k` Vanishing Mod 2 (`zhegalkinTop_zero_of_alt_zero`):**
       Any function with `altSumK k p = 0` has `worldlineSum k p % 2 = 0` (so its top
       Zhegalkin coefficient is `0`, and it cannot equal `carryInd` even mod `2`!).
-/

namespace RotatorCalculusPaper.ZhegalkinWorldline

open RotatorCalculusPaper.Channel2CarryDegree
open RotatorCalculusPaper.BooleanWorldline

/-- Unsigned sum along the `2^k`-tick lexicographic Boolean world line. -/
def worldlineSum (k : Nat) (f : List Bool → Int) : Int :=
  sumRange 0 (2 ^ k) (fun t => f (bitsOf k t))

/-- Top Zhegalkin (ANF) coefficient `a_{1..k}(f) ∈ {0, 1}` = parity of `worldlineSum k f`. -/
def zhegalkinTop (k : Nat) (f : List Bool → Int) : Int :=
  worldlineSum k f % 2

/-- Helper: `(-1)^p % 2 = 1` for all `p : Nat`. -/
theorem neg_one_pow_mod2 (p : Nat) : (-1 : Int) ^ p % 2 = 1 := by
  induction p with
  | zero => decide
  | succ n ih =>
    rw [Int.pow_succ]
    omega

/-- Helper: `paritySign xs * v ≡ v (mod 2)`. -/
theorem paritySign_mul_mod2 (xs : List Bool) (v : Int) :
    (paritySign xs * v) % 2 = v % 2 := by
  unfold paritySign
  rw [Int.mul_emod, neg_one_pow_mod2, Int.one_mul, Int.emod_emod]

/-- Helper: `sumRange` preserves congruence mod `2`. -/
theorem sumRange_mod2_congr (start n : Nat) (g1 g2 : Nat → Int) :
    (∀ t, start ≤ t → t < start + n → g1 t % 2 = g2 t % 2) →
    sumRange start n g1 % 2 = sumRange start n g2 % 2 := by
  induction n generalizing start with
  | zero => intro _; rfl
  | succ k ih =>
    intro h
    dsimp [sumRange]
    have h0 := h start (Nat.le_refl start) (by omega)
    have hr := ih (start + 1) (fun t ht1 ht2 => h t (by omega) (by omega))
    omega

/-- **Theorem Z1 (Sign-Erasure Mod 2: `worldlineAltSum k f % 2 = zhegalkinTop k f`)**:
Over `𝔽₂`, the alternating Walsh sign `(-1)^popcount(t)` disappears identically, so the
top Zhegalkin coefficient equals the parity of the raw count of `1`s along the world line. -/
theorem altSum_mod2_eq_zhegalkinTop (k : Nat) (f : List Bool → Int) :
    worldlineAltSum k f % 2 = zhegalkinTop k f := by
  unfold worldlineAltSum zhegalkinTop worldlineSum
  exact sumRange_mod2_congr 0 (2 ^ k) _ _ (fun t _ _ => paritySign_mul_mod2 (bitsOf k t) (f (bitsOf k t)))

/-- **Theorem Z2 (Channel-2 Carry Has Top Zhegalkin Coefficient `1` for ALL `k : Nat`)**. -/
theorem zhegalkinTop_carryInd (k : Nat) :
    zhegalkinTop k carryInd = 1 := by
  rw [← altSum_mod2_eq_zhegalkinTop, worldline_carryInd_eq_neg_one_pow]
  exact neg_one_pow_mod2 k

/-- **Theorem Z3 (Any Degree-`< k` Function Has Top Zhegalkin Coefficient `0` and Differs From `carryInd` Mod `2`)**. -/
theorem zhegalkinTop_zero_of_alt_zero (k : Nat) (p : List Bool → Int) :
    altSumK k p = 0 → zhegalkinTop k p = 0 ∧ zhegalkinTop k p ≠ zhegalkinTop k carryInd := by
  intro hp
  have hz : zhegalkinTop k p = 0 := by
    rw [← altSum_mod2_eq_zhegalkinTop, ← altSumK_eq_worldlineAltSum, hp]
    decide
  refine ⟨hz, ?_⟩
  rw [hz, zhegalkinTop_carryInd]
  decide

/-- **Theorem Z4 (Odd `#SAT` / Unique-SAT Implies Full Degree `k` Over `𝔽₂`)**:
For ANY `k : Nat` and ANY Boolean formula `f : List Bool → Int`, if the raw count
along the `2^k`-tick world line is odd (`worldlineSum k f % 2 = 1`), then:
  1. `zhegalkinTop k f = 1`;
  2. `altSumK k f ≠ 0` (so `f` cannot be a polynomial of degree `< k`);
  3. for every `p` with `altSumK k p = 0`, `zhegalkinTop k f ≠ zhegalkinTop k p`
     (they cannot even agree modulo `2` along the world line). -/
theorem zhegalkinTop_eq_one_of_odd_count (k : Nat) (f : List Bool → Int) :
    worldlineSum k f % 2 = 1 →
    zhegalkinTop k f = 1 ∧
    altSumK k f ≠ 0 ∧
    (∀ p : List Bool → Int, altSumK k p = 0 → zhegalkinTop k f ≠ zhegalkinTop k p) := by
  intro hodd
  have ht : zhegalkinTop k f = 1 := hodd
  have hne : altSumK k f ≠ 0 := by
    intro h0
    have hz : zhegalkinTop k f = 0 := by
      rw [← altSum_mod2_eq_zhegalkinTop, ← altSumK_eq_worldlineAltSum, h0]
      decide
    rw [ht] at hz
    omega
  refine ⟨ht, hne, ?_⟩
  intro p hp
  have hz : zhegalkinTop k p = 0 := (zhegalkinTop_zero_of_alt_zero k p hp).1
  rw [ht, hz]
  decide

/-- **Corollary Z5 (Unique-SAT Corollary: `#SAT = 1 ⇒ Full Degree `k` Over `𝔽₂`)**. -/
theorem unique_sat_implies_full_degree (k : Nat) (f : List Bool → Int) :
    worldlineSum k f = 1 →
    zhegalkinTop k f = 1 ∧
    altSumK k f ≠ 0 ∧
    (∀ p : List Bool → Int, altSumK k p = 0 → zhegalkinTop k f ≠ zhegalkinTop k p) :=
  fun huniq => zhegalkinTop_eq_one_of_odd_count k f (by rw [huniq]; decide)

/-- **Corollary Z6 (Parity Annihilation for Degree `< k`)**:
Every function with `altSumK k p = 0` has an even world-line sum (`worldlineSum k p % 2 = 0`). -/
theorem worldlineSum_even_of_alt_zero (k : Nat) (p : List Bool → Int) :
    altSumK k p = 0 → worldlineSum k p % 2 = 0 :=
  fun hp => (zhegalkinTop_zero_of_alt_zero k p hp).1

#print axioms altSum_mod2_eq_zhegalkinTop
#print axioms zhegalkinTop_carryInd
#print axioms zhegalkinTop_zero_of_alt_zero
#print axioms zhegalkinTop_eq_one_of_odd_count
#print axioms unique_sat_implies_full_degree
#print axioms worldlineSum_even_of_alt_zero

end RotatorCalculusPaper.ZhegalkinWorldline
