import AxiomGuard
import Channel2CarryDegree

/-!
  WorldlineRankBound.lean — Exact One-Pass Streaming Memory Lower Bound on the Boolean World Line
  ================================================================================================
  Contour 1A (Pure Constructive Mathematics):
  0 external dependencies (no Mathlib), 0 Classical.choice, 0 sorryAx, AxiomGuard clean.

  Formalizes Idea 1 (World-Line Boundary Width / One-Pass Memory):
  Split a `2r`-bit Boolean input into prefix `x` (length `r`, already traversed) and
  suffix `y` (length `r`, yet to be read). Any deterministic one-pass streaming evaluator
  must compress `x` into a state `enc x : Nat` in `{0, ..., M - 1}` such that
  `dec (enc x) y = f x y` for all `x, y`.

  Key theorems (all `r : Nat`, explicit short families — NO random truth-table `largeness`):
    1. `streaming_enc_inj_of_sep`:
       distinct rows of the communication matrix `M_f[x, y] = f x y` force `enc` injective.
    2. `eq_rows_distinct` & `eq_memory_ge_pow2`:
       for equality `eqBool` (description size `O(r)`), any one-pass evaluator needs `M ≥ 2^r`.
    3. `ip_rows_distinct` & `ip_memory_ge_pow2`:
       for inner product mod 2 `ipBool` (description size `O(r)`), any one-pass evaluator needs `M ≥ 2^r`.
    4. `injective_on_range_ge_pow2`:
       pure constructive pigeonhole (`0 Classical.choice`): an injective map from `allBoolLists r`
       into `0..M-1` forces `2^r ≤ M`.
-/

namespace RotatorCalculusPaper.WorldlineRankBound

open RotatorCalculusPaper.Channel2CarryDegree

/-- Constructive equality check on two Boolean lists (short `O(r)` family `EQ_r`). -/
def eqBool : List Bool → List Bool → Bool
  | [], [] => true
  | a :: xs, b :: ys => (a == b) && eqBool xs ys
  | _, _ => false

/-- Constructive inner product mod 2 on two Boolean lists (short `O(r)` family `IP_r`). -/
def ipBool : List Bool → List Bool → Bool
  | [], [] => false
  | a :: xs, b :: ys => Bool.xor (a && b) (ipBool xs ys)
  | _, _ => false

/-- `eqBool x x = true` for all `x`. -/
theorem eqBool_refl (x : List Bool) : eqBool x x = true := by
  induction x with
  | nil => rfl
  | cons a xs ih =>
    dsimp [eqBool]
    rw [ih]
    cases a <;> rfl

/-- `eqBool x y = true → x = y`. -/
theorem eqBool_eq_true_imp_eq (x y : List Bool) : eqBool x y = true → x = y := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => intro _; rfl
    | cons _ _ => intro h; cases h
  | cons a xs ih =>
    cases y with
    | nil => intro h; cases h
    | cons b ys =>
      intro h
      dsimp [eqBool] at h
      cases a <;> cases b
      · change eqBool xs ys = true at h
        rw [ih ys h]
      · cases h
      · cases h
      · change eqBool xs ys = true at h
        rw [ih ys h]

/-- **Row distinctness for `EQ_r`**: for `x₁ ≠ x₂`, suffix `y = x₁` separates them. -/
theorem eq_rows_distinct (x₁ x₂ : List Bool) :
    x₁ ≠ x₂ → ∃ y : List Bool, y.length = x₁.length ∧ eqBool x₁ y ≠ eqBool x₂ y := by
  intro hne
  refine ⟨x₁, rfl, ?_⟩
  rw [eqBool_refl]
  intro h
  exact hne (eqBool_eq_true_imp_eq x₂ x₁ h.symm).symm

/-- `ipBool x` against an all-false vector of the same length is `false`. -/
theorem ipBool_zeros (x : List Bool) : ipBool x (List.replicate x.length false) = false := by
  induction x with
  | nil => rfl
  | cons a xs ih =>
    dsimp [List.length, List.replicate, ipBool]
    rw [ih]
    cases a <;> rfl

/-- **Row distinctness for `IP_r`**: for equal-length `x₁ ≠ x₂`, a single-bit basis vector separates them. -/
theorem ip_rows_distinct (x₁ x₂ : List Bool) :
    x₁.length = x₂.length → x₁ ≠ x₂ →
    ∃ y : List Bool, y.length = x₁.length ∧ ipBool x₁ y ≠ ipBool x₂ y := by
  induction x₁ generalizing x₂ with
  | nil =>
    cases x₂ with
    | nil => intro _ hne; exact absurd rfl hne
    | cons _ _ => intro hlen; cases hlen
  | cons a xs ih =>
    cases x₂ with
    | nil => intro hlen; cases hlen
    | cons b ys =>
      intro hlen hne
      have hlen_tail : xs.length = ys.length := Nat.succ.inj hlen
      cases a <;> cases b
      · have hne_tail : xs ≠ ys := fun h => hne (by rw [h])
        rcases ih ys hlen_tail hne_tail with ⟨y, hyl, hsep⟩
        refine ⟨false :: y, by dsimp [List.length]; rw [hyl], ?_⟩
        dsimp [ipBool]
        rw [Bool.and_false, Bool.false_xor, Bool.false_xor]
        exact hsep
      · refine ⟨true :: List.replicate xs.length false, by simp [List.length_replicate], ?_⟩
        dsimp [ipBool]
        rw [ipBool_zeros xs, hlen_tail, ipBool_zeros ys]
        decide
      · refine ⟨true :: List.replicate xs.length false, by simp [List.length_replicate], ?_⟩
        dsimp [ipBool]
        rw [ipBool_zeros xs, hlen_tail, ipBool_zeros ys]
        decide
      · have hne_tail : xs ≠ ys := fun h => hne (by rw [h])
        rcases ih ys hlen_tail hne_tail with ⟨y, hyl, hsep⟩
        refine ⟨false :: y, by dsimp [List.length]; rw [hyl], ?_⟩
        dsimp [ipBool]
        rw [Bool.and_false, Bool.false_xor, Bool.false_xor]
        exact hsep

/-- **General Injectivity Lemma**: if every distinct `x₁ ≠ x₂` of length `r` has a separating
suffix `y` of length `r`, any correct one-pass prefix encoder `enc` is injective. -/
theorem streaming_enc_inj_of_sep (r : Nat) (f : List Bool → List Bool → Bool)
    (enc : List Bool → Nat) (dec : Nat → List Bool → Bool) :
    (∀ x y : List Bool, x.length = r → y.length = r → dec (enc x) y = f x y) →
    (∀ x₁ x₂ : List Bool, x₁.length = r → x₂.length = r → x₁ ≠ x₂ →
      ∃ y : List Bool, y.length = r ∧ f x₁ y ≠ f x₂ y) →
    ∀ x₁ x₂ : List Bool, x₁.length = r → x₂.length = r → enc x₁ = enc x₂ → x₁ = x₂ := by
  intro hcorr hsep x₁ x₂ hx₁ hx₂ heq
  cases decEq x₁ x₂ with
  | isTrue h => exact h
  | isFalse hne =>
    rcases hsep x₁ x₂ hx₁ hx₂ hne with ⟨y, hy, hf⟩
    have h1 := hcorr x₁ y hx₁ hy
    have h2 := hcorr x₂ y hx₂ hy
    rw [heq] at h1
    exact absurd (h1.symm.trans h2) hf

/-- Constructive membership: every `x ∈ allBoolLists r` has length `r`. -/
theorem mem_allBoolLists_length (r : Nat) (x : List Bool) :
    x ∈ allBoolLists r → x.length = r := by
  induction r generalizing x with
  | zero =>
    dsimp [allBoolLists]
    intro h
    cases h with
    | head => rfl
    | tail _ h' => cases h'
  | succ k ih =>
    dsimp [allBoolLists]
    intro h
    rcases List.mem_append.mp h with hf | ht
    · rcases List.mem_map.mp hf with ⟨xs, hxs, hxeq⟩
      rw [← hxeq]; dsimp [List.length]; rw [ih xs hxs]
    · rcases List.mem_map.mp ht with ⟨xs, hxs, hxeq⟩
      rw [← hxeq]; dsimp [List.length]; rw [ih xs hxs]

/-- Pure constructive no-duplicates predicate (avoids `Classical.choice` from core lemmas). -/
def allDistinct {α : Type} : List α → Prop
  | [] => True
  | x :: xs => (x ∉ xs) ∧ allDistinct xs

theorem allDistinct_append {α : Type} (xs ys : List α) :
    allDistinct xs → allDistinct ys → (∀ a, a ∈ xs → a ∈ ys → False) →
    allDistinct (xs ++ ys) := by
  induction xs with
  | nil => intro _ hy _; exact hy
  | cons x rest ih =>
    intro hx hy hdisj
    refine ⟨?_, ih hx.2 hy (fun a ha hb => hdisj a (List.mem_cons_of_mem x ha) hb)⟩
    intro hmem
    rcases List.mem_append.mp hmem with h1 | h2
    · exact hx.1 h1
    · exact hdisj x (List.mem_cons_self ..) h2

theorem allDistinct_map_on {α β : Type} (f : α → β) (xs : List α) :
    allDistinct xs →
    (∀ a b, a ∈ xs → b ∈ xs → f a = f b → a = b) →
    allDistinct (xs.map f) := by
  induction xs with
  | nil => intro _ _; trivial
  | cons x rest ih =>
    intro hnd hinj
    refine ⟨?_, ih hnd.2 (fun a b ha hb h => hinj a b (List.mem_cons_of_mem x ha) (List.mem_cons_of_mem x hb) h)⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨y, hy, hfy⟩
    have heq := hinj y x (List.mem_cons_of_mem x hy) (List.mem_cons_self ..) hfy
    exact hnd.1 (heq ▸ hy)

theorem allBoolLists_distinct (r : Nat) : allDistinct (allBoolLists r) := by
  induction r with
  | zero =>
    dsimp [allBoolLists, allDistinct]
    exact And.intro (fun h => by cases h) trivial
  | succ k ih =>
    dsimp [allBoolLists]
    have hnf : allDistinct ((allBoolLists k).map (false :: ·)) :=
      allDistinct_map_on _ _ ih (fun _ _ _ _ h => (List.cons.inj h).2)
    have hnt : allDistinct ((allBoolLists k).map (true :: ·)) :=
      allDistinct_map_on _ _ ih (fun _ _ _ _ h => (List.cons.inj h).2)
    refine allDistinct_append _ _ hnf hnt ?_
    intro a ha hb
    rcases List.mem_map.mp ha with ⟨xs, _, hxa⟩
    rcases List.mem_map.mp hb with ⟨ys, _, hyb⟩
    rw [← hxa] at hyb
    cases hyb

/-- Pure constructive pigeonhole: erase a single element `v` from `Nat` list `xs`. -/
def eraseNat (v : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => if x = v then xs else x :: eraseNat v xs

theorem mem_eraseNat_of_ne (v a : Nat) (xs : List Nat) :
    a ∈ xs → a ≠ v → a ∈ eraseNat v xs := by
  induction xs with
  | nil => intro h; cases h
  | cons x rest ih =>
    intro h hne
    dsimp [eraseNat]
    by_cases hx : x = v
    · rw [ite_eq_left hx]
      cases h with
      | head => exact absurd hx hne
      | tail _ h' => exact h'
    · rw [ite_eq_right hx]
      cases h with
      | head => exact List.mem_cons_self ..
      | tail _ h' => exact List.mem_cons_of_mem x (ih h' hne)

theorem length_eraseNat_of_mem (v : Nat) (xs : List Nat) :
    v ∈ xs → (eraseNat v xs).length + 1 = xs.length := by
  induction xs with
  | nil => intro h; cases h
  | cons x rest ih =>
    intro h
    dsimp [eraseNat]
    by_cases hx : x = v
    · rw [ite_eq_left hx]
    · rw [ite_eq_right hx]
      cases h with
      | head => exact absurd rfl hx
      | tail _ h' =>
        have hlen := ih h'
        dsimp [List.length]
        omega

theorem mem_of_mem_eraseNat (v a : Nat) (xs : List Nat) :
    a ∈ eraseNat v xs → a ∈ xs := by
  induction xs with
  | nil => intro h; cases h
  | cons x rest ih =>
    intro h
    dsimp [eraseNat] at h
    by_cases hx : x = v
    · rw [ite_eq_left hx] at h; exact List.mem_cons_of_mem x h
    · rw [ite_eq_right hx] at h
      cases h with
      | head => exact List.mem_cons_self ..
      | tail _ h' => exact List.mem_cons_of_mem x (ih h')

theorem not_mem_eraseNat_of_distinct (v : Nat) (xs : List Nat) :
    allDistinct xs → v ∉ eraseNat v xs := by
  induction xs with
  | nil => intro _ h; cases h
  | cons x rest ih =>
    intro hnd
    dsimp [eraseNat]
    by_cases hx : x = v
    · rw [ite_eq_left hx]; exact hx ▸ hnd.1
    · rw [ite_eq_right hx]
      intro hmem
      cases hmem with
      | head => exact absurd rfl hx
      | tail _ h' => exact ih hnd.2 h'

theorem allDistinct_eraseNat (v : Nat) (xs : List Nat) :
    allDistinct xs → allDistinct (eraseNat v xs) := by
  induction xs with
  | nil => intro _; trivial
  | cons x rest ih =>
    intro hnd
    dsimp [eraseNat]
    by_cases hx : x = v
    · rw [ite_eq_left hx]; exact hnd.2
    · rw [ite_eq_right hx]
      exact ⟨fun hmem => hnd.1 (mem_of_mem_eraseNat v x rest hmem), ih hnd.2⟩

/-- Pure constructive decidable membership on `List Nat` (0 `Classical.choice`). -/
def memNatBool (v : Nat) : List Nat → Bool
  | [] => false
  | x :: xs => if x = v then true else memNatBool v xs

theorem memNatBool_eq_true_imp_mem (v : Nat) (xs : List Nat) :
    memNatBool v xs = true → v ∈ xs := by
  induction xs with
  | nil => intro h; cases h
  | cons x rest ih =>
    dsimp [memNatBool]
    by_cases hx : x = v
    · rw [ite_eq_left hx]; intro _; rw [hx]; exact List.mem_cons_self ..
    · rw [ite_eq_right hx]; intro h; exact List.mem_cons_of_mem x (ih h)

theorem memNatBool_eq_false_imp_not_mem (v : Nat) (xs : List Nat) :
    memNatBool v xs = false → v ∉ xs := by
  induction xs with
  | nil => intro _ h; cases h
  | cons x rest ih =>
    dsimp [memNatBool]
    by_cases hx : x = v
    · rw [ite_eq_left hx]; intro h; cases h
    · rw [ite_eq_right hx]; intro h hmem
      cases hmem with
      | head => exact absurd rfl hx
      | tail _ h' => exact ih h h'

/-- Pure constructive pigeonhole: `allDistinct xs` with `∀ a ∈ xs, a < M` implies `xs.length ≤ M`. -/
theorem length_le_of_distinct_lt (M : Nat) (xs : List Nat) :
    allDistinct xs → (∀ a ∈ xs, a < M) → xs.length ≤ M := by
  induction M generalizing xs with
  | zero =>
    intro _ hlt
    cases xs with
    | nil => exact Nat.le_refl 0
    | cons x _ =>
      have hx := hlt x (List.mem_cons_self ..)
      omega
  | succ m ih =>
    intro hnd hlt
    cases hmem : memNatBool m xs with
    | true =>
      have hm : m ∈ xs := memNatBool_eq_true_imp_mem m xs hmem
      have hdist_er := allDistinct_eraseNat m xs hnd
      have hm_not := not_mem_eraseNat_of_distinct m xs hnd
      have hsub_er : ∀ a ∈ eraseNat m xs, a < m := by
        intro a ha
        have ham := hlt a (mem_of_mem_eraseNat m a xs ha)
        have hne : a ≠ m := fun h => hm_not (h ▸ ha)
        omega
      have hle := ih (eraseNat m xs) hdist_er hsub_er
      have hlen := length_eraseNat_of_mem m xs hm
      omega
    | false =>
      have hm : m ∉ xs := memNatBool_eq_false_imp_not_mem m xs hmem
      have hsub : ∀ a ∈ xs, a < m := by
        intro a ha
        have ham := hlt a ha
        have hne : a ≠ m := fun h => hm (h ▸ ha)
        omega
      exact Nat.le_trans (ih xs hnd hsub) (Nat.le_succ m)

/-- **Constructive Pigeonhole Bound (`M ≥ 2^r`, `0 Classical.choice`)**:
Any function `enc : List Bool → Nat` that is injective on `r`-bit lists and bounded by `M`
forces `2^r ≤ M`. -/
theorem injective_on_range_ge_pow2 (r M : Nat) (enc : List Bool → Nat) :
    (∀ x₁ x₂ : List Bool, x₁.length = r → x₂.length = r → enc x₁ = enc x₂ → x₁ = x₂) →
    (∀ x : List Bool, x.length = r → enc x < M) →
    2 ^ r ≤ M := by
  intro hinj hlt
  have hnd_src := allBoolLists_distinct r
  have hnd_img : allDistinct ((allBoolLists r).map enc) :=
    allDistinct_map_on enc (allBoolLists r) hnd_src (fun x₁ x₂ hx₁ hx₂ heq =>
      hinj x₁ x₂ (mem_allBoolLists_length r x₁ hx₁) (mem_allBoolLists_length r x₂ hx₂) heq)
  have hsub : ∀ a ∈ (allBoolLists r).map enc, a < M := by
    intro a ha
    rcases List.mem_map.mp ha with ⟨x, hx, hax⟩
    rw [← hax]
    exact hlt x (mem_allBoolLists_length r x hx)
  have hle := length_le_of_distinct_lt M ((allBoolLists r).map enc) hnd_img hsub
  rw [List.length_map, allBoolLists_length] at hle
  exact hle

/-- **Theorem R1 (One-Pass Streaming Memory Lower Bound for `EQ_r`)**:
For EVERY `r : Nat`, ANY deterministic one-pass automaton that reads `x` into state `< M`
and then evaluates `eqBool x y` requires **`2^r ≤ M`** states (`≥ r` bits of memory). -/
theorem eq_memory_ge_pow2 (r M : Nat) (enc : List Bool → Nat) (dec : Nat → List Bool → Bool) :
    (∀ x : List Bool, x.length = r → enc x < M) →
    (∀ x y : List Bool, x.length = r → y.length = r → dec (enc x) y = eqBool x y) →
    2 ^ r ≤ M := by
  intro hlt hcorr
  refine injective_on_range_ge_pow2 r M enc ?_ hlt
  exact streaming_enc_inj_of_sep r eqBool enc dec hcorr (fun x₁ x₂ hx₁ hx₂ hne => by
    rcases eq_rows_distinct x₁ x₂ hne with ⟨y, hyl, hsep⟩
    exact ⟨y, by rw [hyl, hx₁], hsep⟩)

/-- **Theorem R2 (One-Pass Streaming Memory Lower Bound for `IP_r`)**:
For EVERY `r : Nat`, ANY deterministic one-pass automaton that reads `x` into state `< M`
and then evaluates `ipBool x y` requires **`2^r ≤ M`** states (`≥ r` bits of memory). -/
theorem ip_memory_ge_pow2 (r M : Nat) (enc : List Bool → Nat) (dec : Nat → List Bool → Bool) :
    (∀ x : List Bool, x.length = r → enc x < M) →
    (∀ x y : List Bool, x.length = r → y.length = r → dec (enc x) y = ipBool x y) →
    2 ^ r ≤ M := by
  intro hlt hcorr
  refine injective_on_range_ge_pow2 r M enc ?_ hlt
  exact streaming_enc_inj_of_sep r ipBool enc dec hcorr (fun x₁ x₂ hx₁ hx₂ hne => by
    rcases ip_rows_distinct x₁ x₂ (hx₁.trans hx₂.symm) hne with ⟨y, hyl, hsep⟩
    exact ⟨y, by rw [hyl, hx₁], hsep⟩)

#print axioms eq_rows_distinct
#print axioms ip_rows_distinct
#print axioms injective_on_range_ge_pow2
#print axioms eq_memory_ge_pow2
#print axioms ip_memory_ge_pow2

end RotatorCalculusPaper.WorldlineRankBound
