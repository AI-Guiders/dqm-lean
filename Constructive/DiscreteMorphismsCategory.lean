import AxiomGuard
import BooleanWorldline
import ProjectiveMeasurementInverse

/-!
  DiscreteMorphismsCategory.lean — Groupoid `M`, Forgetful/Lossy Morphisms & Degree Jump
  =======================================================================================
  Contour 1A (Pure Constructive Mathematics):
  0 external dependencies (no Mathlib), 0 Classical.choice, 0 sorryAx, AxiomGuard clean.

  Unifies the concrete morphisms built across `Constructive/` into one exact categorical layer:

    1. **Category Laws (`comp_id`, `id_comp`, `comp_assoc`):**
       Identity and associative composition on discrete state spaces (0 axioms).
    2. **Reversible Groupoid `M` (`Iso`, `iso_id`, `iso_symm`, `iso_comp`):**
       Bijective morphisms (such as `g` on `M` and projective coordinate swap `projInv`).
    3. **Non-Invertibility Obstruction (`collision_obstructs_left_inv`):**
       Any morphism colliding two distinct inputs (`x ≠ y ∧ f x = f y`) has NO left inverse,
       hence cannot lie in the reversible groupoid `M`.
       Concrete instance: `carryInd_not_left_invertible` (for every width `k ≥ 1`, `carryInd`
       collides two distinct Boolean inputs into `0`!).
    4. **Non-Functoriality of `altSumK = 0` Under Threshold Composition (`threshold_comp_breaks_altSum2_zero`):**
       The additive morphism `add2 (x, y) = x + y` satisfies `altSum2 add2 = 0` (degree 1),
       yet composing with the non-smooth threshold `threshEq2 z = if z = 2 then 1 else 0` yields
       `altSum2 (threshEq2 ∘ add2) = 1 ≠ 0` (degree jumps from `1` to `2`!).
-/

namespace RotatorCalculusPaper.DiscreteMorphismsCategory

open RotatorCalculusPaper.Channel2CarryDegree
open RotatorCalculusPaper.BooleanWorldline
open RotatorCalculusPaper.ProjectiveMeasurementInverse

/-! ## 1. Discrete Category Laws -/

/-- Identity morphism. -/
def idM {α : Type} (x : α) : α := x

/-- Morphism composition `g ∘ f`. -/
def compM {α β γ : Type} (g : β → γ) (f : α → β) (x : α) : γ := g (f x)

theorem id_comp {α β : Type} (f : α → β) : compM idM f = f := rfl
theorem comp_id {α β : Type} (f : α → β) : compM f idM = f := rfl

theorem comp_assoc {α β γ δ : Type} (h : γ → δ) (g : β → γ) (f : α → β) :
    compM (compM h g) f = compM h (compM g f) := rfl

/-! ## 2. Reversible Groupoid Structure (`M`-Layer Bijections) -/

/-- An invertible morphism (isomorphism in the reversible groupoid `M`). -/
structure Iso (α β : Type) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y

def isoId (α : Type) : Iso α α :=
  ⟨idM, idM, fun _ => rfl, fun _ => rfl⟩

def isoSymm {α β : Type} (e : Iso α β) : Iso β α :=
  ⟨e.invFun, e.toFun, e.right_inv, e.left_inv⟩

def isoComp {α β γ : Type} (e2 : Iso β γ) (e1 : Iso α β) : Iso α γ :=
  ⟨compM e2.toFun e1.toFun,
   compM e1.invFun e2.invFun,
   fun x => by dsimp [compM]; rw [e2.left_inv, e1.left_inv],
   fun z => by dsimp [compM]; rw [e1.right_inv, e2.right_inv]⟩

/-- Concrete groupoid element: the projective coordinate-swap involution `ι([w:d]) = [d:w]`. -/
def projInvIso : Iso (Int × Int) (Int × Int) :=
  ⟨projInv, projInv, projInv_involutive, projInv_involutive⟩

/-! ## 3. Irreversible (Lossy) Morphisms Outside the Groupoid `M` -/

/-- **Theorem CAT-1 (Collision Obstructs Left Inverse)**:
If `f` maps two distinct inputs `x ≠ y` to the same output, then `f` has NO left inverse
and cannot be an isomorphism in the reversible groupoid `M`. -/
theorem collision_obstructs_left_inv {α β : Type} (f : α → β) (x y : α) :
    x ≠ y → f x = f y → ∀ (h : β → α), compM h f ≠ idM := by
  intro hne heq h hinv
  have hx : h (f x) = x := congrFun hinv x
  have hy : h (f y) = y := congrFun hinv y
  apply hne
  rw [← hx, ← hy, heq]

/-- **Theorem CAT-2 (Channel-2 Carry Is Not Left-Invertible for Any `k ≥ 2`)**:
For every width `k ≥ 2`, `carryInd` collides `[false, false, ...]` and `[true, false, ...]`
into `0`, so no inverse morphism exists (it lies strictly outside the groupoid `M`). -/
theorem carryInd_not_left_invertible (tail : List Bool) :
    ∀ (h : Int → List Bool), compM h carryInd ≠ idM := by
  have hne : (false :: false :: tail) ≠ (true :: false :: tail) := by
    intro heq
    cases heq
  have hcol : carryInd (false :: false :: tail) = carryInd (true :: false :: tail) := by
    rfl
  exact collision_obstructs_left_inv carryInd
    (false :: false :: tail) (true :: false :: tail) hne hcol

/-! ## 4. Non-Functorial Degree Jump Under Threshold Composition -/

/-- Additive (degree-1) morphism `add2 (x, y) = x + y`. -/
def add2 (x y : Int) : Int := x + y

/-- Non-smooth threshold morphism `threshEq2 z = 1` iff `z = 2`, else `0`. -/
def threshEq2 (z : Int) : Int := if z = 2 then 1 else 0

/-- **Theorem CAT-3 (Composition With a Non-Smooth Threshold Breaks `altSum2 = 0`)**:
The additive morphism `add2` has `altSum2 add2 = 0` (degree `1`), yet composing it with
the non-smooth threshold `threshEq2` gives `altSum2 (threshEq2 ∘ add2) = 1 ≠ 0` (degree `2`). -/
theorem threshold_comp_breaks_altSum2_zero :
    altSum2 add2 = 0 ∧
    altSum2 (fun x y => threshEq2 (add2 x y)) = 1 ∧
    altSum2 (fun x y => threshEq2 (add2 x y)) ≠ 0 := by
  decide

/-- **Theorem CAT-4 (Same Phenomenon Along the 4-Tick Lexicographic World Line)**:
Connects directly to `BooleanWorldline.worldlineAltSum` on `k = 2`. -/
theorem threshold_comp_worldline_jump :
    worldlineAltSum 2 (fun xs => match xs with
      | [a, b] => add2 (b2i a) (b2i b)
      | _ => 0) = 0 ∧
    worldlineAltSum 2 (fun xs => match xs with
      | [a, b] => threshEq2 (add2 (b2i a) (b2i b))
      | _ => 0) = 1 := by
  decide

#print axioms id_comp
#print axioms comp_assoc
#print axioms projInvIso
#print axioms collision_obstructs_left_inv
#print axioms carryInd_not_left_invertible
#print axioms threshold_comp_breaks_altSum2_zero
#print axioms threshold_comp_worldline_jump

end RotatorCalculusPaper.DiscreteMorphismsCategory
