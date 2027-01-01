import AxiomGuard
import Channel2CarryDegree
import BooleanWorldline
import ZhegalkinWorldline

/-!
  Parity2SatReduction.lean — Exact Clause-Rotation Reduction `⊕CNF-SAT → ⊕2-SAT`
  ===============================================================================
  Contour 1A (Pure Constructive Mathematics):
  0 external dependencies (no Mathlib), 0 Classical.choice, 0 sorryAx, AxiomGuard clean.

  Formalizes the elementary parity-preserving clause rotation reduction (every `k`-clause
  `c = (ℓ₁ ∨ ... ∨ ℓ_k)` is replaced by `k` binary clauses `(¬u ∨ ¬ℓ₁) ∧ ... ∧ (¬u ∨ ¬ℓ_k)`
  with one fresh variable `u`):

    * If `evalClause c = true`:  `u = false` satisfies all `k` 2-clauses, `u = true` violates one
      → exactly `1` extension (`≡ 1 mod 2`).
    * If `evalClause c = false`: both `u = false` and `u = true` satisfy all `k` 2-clauses
      → exactly `2` extensions (`≡ 0 mod 2`).

  Main exact theorems (0 `Classical.choice`, 0 `sorryAx`):
    1. `clause_rotation_count`:
       `b2n (rotatedClause false c) + b2n (rotatedClause true c) = if evalClause c then 1 else 2`.
    2. `clause_rotation_parity`:
       `(b2n (rotatedClause false c) + b2n (rotatedClause true c)) % 2 = b2n (evalClause c)`.
    3. `cnf_rotation_parity`:
       For EVERY CNF formula `cs : List (List Bool)`, summing over all `2^m` fresh-variable
       extensions `u ∈ {0,1}^m` preserves `evalCnf cs` modulo `2`.
    4. `worldline_cnf_rotation_parity`:
       Summing over ALL `x ∈ allBoolLists n` preserves `worldlineSum % 2` (`⊕SAT` / `zhegalkinTop`)
       identically — reducing ANY `⊕CNF-SAT` (including `⊕3-SAT`) to `⊕2-SAT` with `n + m` variables.
-/

namespace RotatorCalculusPaper.Parity2SatReduction

open RotatorCalculusPaper.Channel2CarryDegree
open RotatorCalculusPaper.BooleanWorldline
open RotatorCalculusPaper.ZhegalkinWorldline

/-- Boolean to `Nat` indicator (`true ↦ 1`, `false ↦ 0`). -/
def b2n (b : Bool) : Nat := if b then 1 else 0

/-- Evaluate a single disjunctive clause (list of literal truth values). -/
def evalClause : List Bool → Bool
  | [] => false
  | l :: ls => l || evalClause ls

/-- Evaluate the rotated conjunction of 2-clauses `⋀_i (¬u ∨ ¬ℓ_i)` for a fresh variable `u`. -/
def rotatedClause (u : Bool) : List Bool → Bool
  | [] => true
  | l :: ls => (!u || !l) && rotatedClause u ls

/-- For `u = false`, every rotated 2-clause `(¬false ∨ ¬ℓ_i)` is identically `true`. -/
theorem rotatedClause_false (c : List Bool) : rotatedClause false c = true := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
    dsimp [rotatedClause]
    exact ih

/-- For `u = true`, `rotatedClause true c = !(evalClause c)`. -/
theorem rotatedClause_true (c : List Bool) : rotatedClause true c = !(evalClause c) := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
    dsimp [rotatedClause, evalClause]
    cases l <;> simp [ih]

/-- **Lemma R1 (Exact Extension Count for a Single Clause Rotation)**:
  * `evalClause c = true`  → `1` satisfying extension (`u = false`);
  * `evalClause c = false` → `2` satisfying extensions (`u = false` and `u = true`). -/
theorem clause_rotation_count (c : List Bool) :
    b2n (rotatedClause false c) + b2n (rotatedClause true c) =
      if evalClause c then 1 else 2 := by
  rw [rotatedClause_false, rotatedClause_true]
  cases evalClause c <;> decide

/-- **Theorem R2 (Single-Clause Parity Preservation)**:
For EVERY clause `c` of ANY width `k`, rotating `c` into `k` 2-clauses preserves truth mod `2`. -/
theorem clause_rotation_parity (c : List Bool) :
    (b2n (rotatedClause false c) + b2n (rotatedClause true c)) % 2 = b2n (evalClause c) := by
  rw [clause_rotation_count]
  cases evalClause c <;> decide

/-- Evaluate a CNF formula (conjunction of disjunctive clauses). -/
def evalCnf : List (List Bool) → Bool
  | [] => true
  | c :: cs => evalClause c && evalCnf cs

/-- Count of fresh-variable assignments `u ∈ {0,1}^m` satisfying the rotated 2-CNF. -/
def rotatedCount : List (List Bool) → Nat
  | [] => 1
  | c :: cs =>
    (b2n (rotatedClause false c) + b2n (rotatedClause true c)) * rotatedCount cs

/-- **Theorem R3 (Whole-CNF Parity Preservation Under Clause Rotation)**:
For EVERY CNF formula `cs` of `m` clauses (of arbitrary widths), the number of
satisfying extensions of the fresh variables `u₁, ..., u_m` satisfies
`rotatedCount cs % 2 = b2n (evalCnf cs)`. -/
theorem cnf_rotation_parity (cs : List (List Bool)) :
    rotatedCount cs % 2 = b2n (evalCnf cs) := by
  induction cs with
  | nil => decide
  | cons c rest ih =>
    dsimp [rotatedCount, evalCnf]
    rw [Nat.mul_mod, clause_rotation_parity, ih]
    cases evalClause c <;> cases evalCnf rest <;> decide

/-- Sum of `Int` values over any finite list of inputs. -/
def sumOver {α : Type} (xs : List α) (f : α → Int) : Int :=
  match xs with
  | [] => 0
  | x :: rest => f x + sumOver rest f

/-- **Theorem R4 (Parity Preservation Over ANY Finite Assignment Domain)**:
Rotating every clause preserves `∑ f(x) mod 2` identically on any list of assignments `xs`. -/
theorem sumOver_cnf_rotation_parity {α : Type} (xs : List α) (cnf : α → List (List Bool)) :
    sumOver xs (fun x => (rotatedCount (cnf x) : Int)) % 2 =
    sumOver xs (fun x => (b2n (evalCnf (cnf x)) : Int)) % 2 := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    dsimp [sumOver]
    have hx : (rotatedCount (cnf x) : Int) % 2 = (b2n (evalCnf (cnf x)) : Int) % 2 := by
      have hnat := cnf_rotation_parity (cnf x)
      omega
    omega

/-- **Theorem R5 (World-Line `⊕CNF-SAT → ⊕2-SAT` Equivalence)**:
Along the entire `2^n`-tick lexicographic Boolean world line, rotating every clause of
an arbitrary CNF formula `cnf` into binary 2-clauses preserves `zhegalkinTop` (`⊕SAT`)
identically. -/
theorem worldline_cnf_rotation_parity (n : Nat) (cnf : List Bool → List (List Bool)) :
    zhegalkinTop n (fun x => (rotatedCount (cnf x) : Int)) =
    zhegalkinTop n (fun x => (b2n (evalCnf (cnf x)) : Int)) := by
  unfold zhegalkinTop worldlineSum
  exact sumRange_mod2_congr 0 (2 ^ n) _ _ (fun t _ _ => by
    dsimp only
    have hnat := cnf_rotation_parity (cnf (bitsOf n t))
    omega)

#print axioms clause_rotation_count
#print axioms clause_rotation_parity
#print axioms cnf_rotation_parity
#print axioms sumOver_cnf_rotation_parity
#print axioms worldline_cnf_rotation_parity

end RotatorCalculusPaper.Parity2SatReduction
