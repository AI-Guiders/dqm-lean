/-!
# Pauli–Vacuum Edge-Flux Transport on `O_2(3)` (Zero `cap`, Zero `mod W`)

Pure constructive proof (`0 Mathlib`, `0 Classical.choice`, `0 sorryAx`) of the
exact parameter-free edge-flux formula dictated by `M` itself:

    J_M(x → y) =
      if s ≥ 0 then  ((q_x - 1) * (4096 - q_y) * s)     / (12 * 128 * 4096)
               else -((q_y - 1) * (4096 - q_x) * (-s))  / (12 * 128 * 4096)

where `|N(3)| = 12`, `Q_□ = 128`, `K_P^2 = 4096`, `den = 12 * 128 * 4096 = 6_291_456`.

Proved without any `cap`, `clamp`, or cyclic `mod W`:
1. `pauli_flux_antisymm`: `J_M(y → x, -s) = -J_M(x → y, s)` (`A3` exact global conservation).
2. `pauli_flux_vacuum_zero`: at `q_x = 1, s ≥ 0`, `J_M = 0` (nothing to take from vacuum).
3. `pauli_flux_ceiling_zero`: at `q_x = 4096, s ≤ 0`, `J_M = 0` (no room under Pauli ceiling).
4. `pauli_flux_edge_out_bound`: `12 * J_M(x → y, s) ≤ q_x - 1` (`A5` per-edge share).
5. `pauli_flux_edge_in_bound`: `12 * (-J_M(x → y, s)) ≤ 4096 - q_x` (`A7` per-edge share).
6. `pauli_step_in_bounds`: for any neighborhood of `≤ 12` links with `q_y ∈ [1, 4096]`
   and `|s_y| ≤ 128`, `1 ≤ q_x - ∑ J_M ≤ 4096` (`A5` and `A7` automatically!).
7. `pauli_verlet_time_reversal`: reversible two-tick lift `(p, c) ↦ (c, 2c - p - divJ c)`
   recovers `p` exactly with zero information loss (`A13`) when coupled to the
   division-free integer flux numerator.
-/

namespace Constructive.PauliTransport

def nLinks : Int := 12
def qSquare : Int := 128
def qMax : Int := 4096
def fluxDen : Int := nLinks * qSquare * qMax

theorem fluxDen_eq : fluxDen = 6291456 := by decide
theorem fluxDen_pos : 0 < fluxDen := by decide

/-- Parameter-free Pauli–vacuum edge flux `J_M(x → y)` using only constants of `M`.
    Zero `cap`, zero `clamp`, zero `mod W`. -/
def pauliFlux (qx qy s : Int) : Int :=
  if 0 ≤ s then
    ((qx - 1) * (qMax - qy) * s) / fluxDen
  else
    -(((qy - 1) * (qMax - qx) * (-s)) / fluxDen)

/-- Exact antisymmetry: `J_M(y → x, -s) = -J_M(x → y, s)` (`A3` pairwise conservation). -/
theorem pauli_flux_antisymm (qx qy s : Int) :
    pauliFlux qy qx (-s) = -pauliFlux qx qy s := by
  unfold pauliFlux
  split
  · rename_i h1
    split
    · rename_i h2
      have hz : s = 0 := by omega
      subst hz; simp
    · rw [Int.neg_neg]
  · rename_i h1
    split
    · rw [Int.neg_neg]
    · rename_i h2; omega

/-- Nothing can be drained from vacuum `q_x = 1` when `s ≥ 0`. -/
theorem pauli_flux_vacuum_zero (qy s : Int) (hs : 0 ≤ s) :
    pauliFlux 1 qy s = 0 := by
  unfold pauliFlux
  simp [hs]

/-- Nothing can be added to a Pauli-full cell `q_x = 4096` when `s ≤ 0`. -/
theorem pauli_flux_ceiling_zero (qy s : Int) (hs : s ≤ 0) :
    pauliFlux qMax qy s = 0 := by
  unfold pauliFlux
  split
  · rename_i h0
    have hz : s = 0 := by omega
    subst hz; simp
  · simp

/-- Per-edge outflow share bound: `12 * J_M(q_x → q_y, s) ≤ q_x - 1` (`A5`). -/
theorem pauli_flux_edge_out_bound (qx qy s : Int)
    (hqx1 : 1 ≤ qx) (_hqx2 : qx ≤ qMax)
    (hqy1 : 1 ≤ qy) (hqy2 : qy ≤ qMax)
    (_hs1 : -qSquare ≤ s) (hs2 : s ≤ qSquare) :
    nLinks * pauliFlux qx qy s ≤ qx - 1 := by
  unfold pauliFlux
  split
  · rename_i hs
    have hnum_le : (qx - 1) * (qMax - qy) * s ≤ (qx - 1) * (qMax * qSquare) := by
      have ha : 0 ≤ qx - 1 := by omega
      have hb : 0 ≤ qMax - qy := by omega
      have h1 : (qx - 1) * (qMax - qy) ≤ (qx - 1) * qMax :=
        Int.mul_le_mul_of_nonneg_left (by omega) ha
      have h2 : (qx - 1) * (qMax - qy) * s ≤ (qx - 1) * qMax * s :=
        Int.mul_le_mul_of_nonneg_right h1 hs
      have h3 : (qx - 1) * qMax * s ≤ (qx - 1) * qMax * qSquare :=
        Int.mul_le_mul_of_nonneg_left hs2 (Int.mul_nonneg ha (by decide))
      calc (qx - 1) * (qMax - qy) * s
          ≤ (qx - 1) * qMax * s := h2
        _ ≤ (qx - 1) * qMax * qSquare := h3
        _ = (qx - 1) * (qMax * qSquare) := by rw [Int.mul_assoc]
    have hdiv_mul :
        (((qx - 1) * (qMax - qy) * s) / fluxDen) * fluxDen ≤ (qx - 1) * (qMax * qSquare) := by
      have hdm := Int.ediv_mul_le ((qx - 1) * (qMax - qy) * s) (by decide : fluxDen ≠ 0)
      exact Int.le_trans hdm hnum_le
    have hden_eq : fluxDen = nLinks * (qMax * qSquare) := by decide
    have hpos_mq : (0 : Int) < qMax * qSquare := by decide
    have : (nLinks * (((qx - 1) * (qMax - qy) * s) / fluxDen)) * (qMax * qSquare) ≤
           (qx - 1) * (qMax * qSquare) := by
      have hre : (nLinks * (((qx - 1) * (qMax - qy) * s) / fluxDen)) * (qMax * qSquare) =
                 (((qx - 1) * (qMax - qy) * s) / fluxDen) * (nLinks * (qMax * qSquare)) := by
        rw [Int.mul_comm nLinks, Int.mul_assoc]
      rw [hre, ← hden_eq]
      exact hdiv_mul
    exact Int.le_of_mul_le_mul_right this hpos_mq
  · rename_i hs
    have hnonneg : 0 ≤ (qy - 1) * (qMax - qx) * (-s) := by
      apply Int.mul_nonneg
      · apply Int.mul_nonneg <;> omega
      · omega
    have hq_nonneg : 0 ≤ ((qy - 1) * (qMax - qx) * (-s)) / fluxDen :=
      Int.ediv_nonneg hnonneg (by decide)
    have hlinks : (0 : Int) ≤ nLinks := by decide
    have : nLinks * (-(((qy - 1) * (qMax - qx) * (-s)) / fluxDen)) ≤ 0 := by
      rw [Int.mul_neg]
      have := Int.mul_nonneg hlinks hq_nonneg
      omega
    omega

/-- Per-edge inflow share bound: `12 * (-J_M(q_x → q_y, s)) ≤ 4096 - q_x` (`A7`). -/
theorem pauli_flux_edge_in_bound (qx qy s : Int)
    (hqx1 : 1 ≤ qx) (hqx2 : qx ≤ qMax)
    (hqy1 : 1 ≤ qy) (hqy2 : qy ≤ qMax)
    (hs1 : -qSquare ≤ s) (_hs2 : s ≤ qSquare) :
    nLinks * (-pauliFlux qx qy s) ≤ qMax - qx := by
  have hanti : -pauliFlux qx qy s = pauliFlux qy qx (-s) := by
    rw [pauli_flux_antisymm]
  -- Symmetrically, bound `12 * J_M(q_y → q_x, -s)` by `qMax - q_x` directly.
  rw [hanti]
  unfold pauliFlux
  split
  · rename_i hns
    have hnum_le : (qy - 1) * (qMax - qx) * (-s) ≤ (qMax - qx) * (qMax * qSquare) := by
      have ha : 0 ≤ qMax - qx := by omega
      have hb : 0 ≤ qy - 1 := by omega
      have h1 : (qy - 1) * (qMax - qx) ≤ qMax * (qMax - qx) :=
        Int.mul_le_mul_of_nonneg_right (by omega) ha
      have h2 : (qy - 1) * (qMax - qx) * (-s) ≤ qMax * (qMax - qx) * (-s) :=
        Int.mul_le_mul_of_nonneg_right h1 hns
      have h3 : qMax * (qMax - qx) * (-s) ≤ qMax * (qMax - qx) * qSquare :=
        Int.mul_le_mul_of_nonneg_left (by omega) (Int.mul_nonneg (by decide) ha)
      calc (qy - 1) * (qMax - qx) * (-s)
          ≤ qMax * (qMax - qx) * (-s) := h2
        _ ≤ qMax * (qMax - qx) * qSquare := h3
        _ = (qMax - qx) * (qMax * qSquare) := by
              rw [Int.mul_comm qMax (qMax - qx), Int.mul_assoc]
    have hdiv_mul :
        (((qy - 1) * (qMax - qx) * (-s)) / fluxDen) * fluxDen ≤ (qMax - qx) * (qMax * qSquare) := by
      have hdm := Int.ediv_mul_le ((qy - 1) * (qMax - qx) * (-s)) (by decide : fluxDen ≠ 0)
      exact Int.le_trans hdm hnum_le
    have hden_eq : fluxDen = nLinks * (qMax * qSquare) := by decide
    have hpos_mq : (0 : Int) < qMax * qSquare := by decide
    have : (nLinks * (((qy - 1) * (qMax - qx) * (-s)) / fluxDen)) * (qMax * qSquare) ≤
           (qMax - qx) * (qMax * qSquare) := by
      have hre : (nLinks * (((qy - 1) * (qMax - qx) * (-s)) / fluxDen)) * (qMax * qSquare) =
                 (((qy - 1) * (qMax - qx) * (-s)) / fluxDen) * (nLinks * (qMax * qSquare)) := by
        rw [Int.mul_comm nLinks, Int.mul_assoc]
      rw [hre, ← hden_eq]
      exact hdiv_mul
    exact Int.le_of_mul_le_mul_right this hpos_mq
  · rename_i hns
    have hnonneg : 0 ≤ (qx - 1) * (qMax - qy) * (- -s) := by
      apply Int.mul_nonneg
      · apply Int.mul_nonneg <;> omega
      · omega
    have hq_nonneg : 0 ≤ ((qx - 1) * (qMax - qy) * (- -s)) / fluxDen :=
      Int.ediv_nonneg hnonneg (by decide)
    have hlinks : (0 : Int) ≤ nLinks := by decide
    have : nLinks * (-(((qx - 1) * (qMax - qy) * (- -s)) / fluxDen)) ≤ 0 := by
      rw [Int.mul_neg]
      have := Int.mul_nonneg hlinks hq_nonneg
      omega
    omega

/-- Sum of `pauliFlux` over a list of neighbor pairs `(q_y, s)`. -/
def sumPauliFlux (qx : Int) : List (Int × Int) → Int
  | [] => 0
  | (qy, s) :: rest => pauliFlux qx qy s + sumPauliFlux qx rest

/-- Sum bound: `12 * sumPauliFlux ≤ len * (q_x - 1)` (`A5`). -/
theorem sum_pauli_flux_out_bound (qx : Int) (nbs : List (Int × Int))
    (hqx1 : 1 ≤ qx) (hqx2 : qx ≤ qMax)
    (hvalid : ∀ p ∈ nbs, 1 ≤ p.1 ∧ p.1 ≤ qMax ∧ -qSquare ≤ p.2 ∧ p.2 ≤ qSquare) :
    nLinks * sumPauliFlux qx nbs ≤ (nbs.length : Int) * (qx - 1) := by
  induction nbs with
  | nil => simp only [sumPauliFlux, List.length_nil]; omega
  | cons hd tl ih =>
    simp only [sumPauliFlux, List.length_cons]
    have hhd := hvalid hd (List.Mem.head _)
    have h1 := pauli_flux_edge_out_bound qx hd.1 hd.2 hqx1 hqx2 hhd.1 hhd.2.1 hhd.2.2.1 hhd.2.2.2
    have h2 := ih (fun p hp => hvalid p (List.Mem.tail _ hp))
    rw [Int.mul_add]
    have hstep : ((tl.length + 1 : Nat) : Int) * (qx - 1) = (qx - 1) + (tl.length : Int) * (qx - 1) := by
      rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul, Int.add_comm]
    rw [hstep]
    omega

/-- Sum bound: `12 * (-sumPauliFlux) ≤ len * (4096 - q_x)` (`A7`). -/
theorem sum_pauli_flux_in_bound (qx : Int) (nbs : List (Int × Int))
    (hqx1 : 1 ≤ qx) (hqx2 : qx ≤ qMax)
    (hvalid : ∀ p ∈ nbs, 1 ≤ p.1 ∧ p.1 ≤ qMax ∧ -qSquare ≤ p.2 ∧ p.2 ≤ qSquare) :
    nLinks * (-sumPauliFlux qx nbs) ≤ (nbs.length : Int) * (qMax - qx) := by
  induction nbs with
  | nil => simp only [sumPauliFlux, List.length_nil]; omega
  | cons hd tl ih =>
    simp only [sumPauliFlux, List.length_cons]
    have hhd := hvalid hd (List.Mem.head _)
    have h1 := pauli_flux_edge_in_bound qx hd.1 hd.2 hqx1 hqx2 hhd.1 hhd.2.1 hhd.2.2.1 hhd.2.2.2
    have h2 := ih (fun p hp => hvalid p (List.Mem.tail _ hp))
    have hneg : -(pauliFlux qx hd.1 hd.2 + sumPauliFlux qx tl) =
                (-pauliFlux qx hd.1 hd.2) + (-sumPauliFlux qx tl) := by omega
    rw [hneg, Int.mul_add]
    have hstep : ((tl.length + 1 : Nat) : Int) * (qMax - qx) =
                 (qMax - qx) + (tl.length : Int) * (qMax - qx) := by
      rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul, Int.add_comm]
    rw [hstep]
    omega

/-- **Main Bound Theorem (`A5` + `A7` with ZERO `cap`, ZERO `clamp`, ZERO `mod W`)**:
    For any valid state `q_x ∈ [1, 4096]` and any neighborhood of `≤ 12` links
    with `q_y ∈ [1, 4096]` and `|s_y| ≤ 128`, the single-tick update
    `q_x' = q_x - sumPauliFlux q_x nbs` stays inside `[1, 4096]` automatically. -/
theorem pauli_step_in_bounds (qx : Int) (nbs : List (Int × Int))
    (hqx1 : 1 ≤ qx) (hqx2 : qx ≤ qMax)
    (hlen : (nbs.length : Int) ≤ nLinks)
    (hvalid : ∀ p ∈ nbs, 1 ≤ p.1 ∧ p.1 ≤ qMax ∧ -qSquare ≤ p.2 ∧ p.2 ≤ qSquare) :
    1 ≤ qx - sumPauliFlux qx nbs ∧ qx - sumPauliFlux qx nbs ≤ qMax := by
  have hout := sum_pauli_flux_out_bound qx nbs hqx1 hqx2 hvalid
  have hin := sum_pauli_flux_in_bound qx nbs hqx1 hqx2 hvalid
  have hd1 : 0 ≤ (nLinks - (nbs.length : Int)) * (qx - 1) := Int.mul_nonneg (by omega) (by omega)
  have hs1 := Int.sub_mul nLinks (nbs.length : Int) (qx - 1)
  have hd2 : 0 ≤ (nLinks - (nbs.length : Int)) * (qMax - qx) := Int.mul_nonneg (by omega) (by omega)
  have hs2 := Int.sub_mul nLinks (nbs.length : Int) (qMax - qx)
  have h1 : 12 * sumPauliFlux qx nbs ≤ 12 * (qx - 1) := by
    have : nLinks * sumPauliFlux qx nbs ≤ nLinks * (qx - 1) := by omega
    exact this
  have h2 : 12 * (-sumPauliFlux qx nbs) ≤ 12 * (qMax - qx) := by
    have : nLinks * (-sumPauliFlux qx nbs) ≤ nLinks * (qMax - qx) := by omega
    exact this
  exact ⟨by omega, by omega⟩

/-- Division-free integer flux numerator `N_M(q_x → q_y, s)` (zero truncation loss). -/
def pauliFluxNum (qx qy s : Int) : Int :=
  if 0 ≤ s then (qx - 1) * (qMax - qy) * s
           else -((qy - 1) * (qMax - qx) * (-s))

/-- Exact antisymmetry of the division-free numerator (`A3` with zero remainder loss). -/
theorem pauli_flux_num_antisymm (qx qy s : Int) :
    pauliFluxNum qy qx (-s) = -pauliFluxNum qx qy s := by
  unfold pauliFluxNum
  split
  · rename_i h1
    split
    · rename_i h2
      have hz : s = 0 := by omega
      subst hz; simp
    · rw [Int.neg_neg]
  · rename_i h1
    split
    · rw [Int.neg_neg]
    · rename_i h2; omega

/-- Reversible two-tick lift on exact integer weights (zero division, zero information loss `A13`). -/
def revWeightStep (divJ : Int → Int) (p c : Int) : Int × Int :=
  (c, 2 * c - p - divJ c)

/-- Exact time-reversal (`A13`): swapping `(c, next)` and stepping once recovers `p` identically. -/
theorem rev_weight_time_reversal (divJ : Int → Int) (p c : Int) :
    let (_, next) := revWeightStep divJ p c
    (revWeightStep divJ next c).2 = p := by
  simp [revWeightStep]
  omega

end Constructive.PauliTransport
