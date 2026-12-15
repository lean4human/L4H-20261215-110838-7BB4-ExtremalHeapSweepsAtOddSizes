import EvenSweep
import D5.S3.Combinatorics.Permutation.RussoExtremalHeap

open Equiv Equiv.Perm
open D5.S3.Combinatorics.Permutation.RussoHeapLowerSweep
open D5.S3.Combinatorics.Permutation.RussoExtremalHeap

open private top_parking_order_bijective
  from D5.S3.Combinatorics.Permutation.RussoExtremalHeap

namespace RussoExtremalOdd

noncomputable def evenQuotient {N r : ℕ} [NeZero N] (hr : r ≤ N) (hpos : 2 ≤ r) :
    Perm (Fin N) :=
  ((executeSwaps (penSweep N r) 1).symm ^ r) * (evenArray hr hpos).symm

private theorem evenArray_self_inverse {N r : ℕ} [NeZero N] (hr : r ≤ N)
    (hpos : 2 ≤ r) (he : r % 2 = 0) (x : Fin N) (hx : x.val < r) :
    ((evenArray hr hpos).symm x).val =
      if x.val = 0 ∧ r % 4 = 0 then r - 2 else
        if x.val = 1 ∧ r % 4 = 0 then r - 1 else r - 1 - x.val := by
  let v := if x.val = 0 ∧ r % 4 = 0 then r - 2 else
    if x.val = 1 ∧ r % 4 = 0 then r - 1 else r - 1 - x.val
  have hv : v < r := by dsimp [v]; split_ifs <;> omega
  suffices (evenArray hr hpos).symm x = slot N v by rw [this, slot_val (hv.trans_le hr)]
  apply (evenArray hr hpos).injective
  rw [apply_symm_apply]
  apply Fin.ext
  rw [evenArray_value hr hpos he, slot_val (hv.trans_le hr), ite_eq_left hv]
  simp only [russoOddExtremalArrayValue, show r % 4 ≠ 1 by omega, or_false]
  dsimp [v]
  split_ifs <;> omega

private theorem zero_arrow {N a x : ℕ} [NeZero N] (hr : 4 * a + 4 ≤ N) (hx : x < 4 * a + 4) :
    evenQuotient hr (by omega) (slot N x) = slot N (evenZeroArrow a x) := by
  let r := 4 * a + 4
  let y := if x = 0 then r - 2 else if x = 1 then r - 1 else r - 1 - x
  have hy : y < r := by dsimp [y]; split_ifs <;> omega
  have hrev : (evenArray hr (by omega)).symm (slot N x) = slot N y := by
    apply Fin.ext
    rw [evenArray_self_inverse hr (by omega) (by omega) _ (by rwa [slot_val (by omega)]),
      slot_val (by omega : x < N), slot_val (by omega : y < N)]
    simp [y, r]
  rw [evenQuotient, mul_apply, hrev, zero_pen_net hr]
  change (evenZeroNet N (4 * a + 2) ^ (4 * a + 4)).symm (slot N y) = _
  rw [evenZeroNet_inverse hr (by omega)]
  congr 1
  simp only [y, r, evenZeroArrow, inverseShift]
  split_ifs <;> omega

private theorem zero_orbit {N a : ℕ} [NeZero N] (hr : 4 * a + 4 ≤ N) (i : ℕ)
    (hi : i < 4 * a + 4) :
    (evenQuotient hr (by omega) ^ i) (slot N (4 * a + 4 - 1)) =
      slot N (evenZeroOrder a i) := by
  induction i with
  | zero =>
    rw [pow_zero, one_apply, evenZeroOrder_start]
    congr 1
  | succ i ih =>
    rw [pow_succ', mul_apply, ih (by omega), zero_arrow hr (evenZeroOrder_lt (by omega)),
      evenZeroOrder_step (by omega : i < 4 * a + 4), Nat.mod_eq_of_lt hi]

private theorem formPerm_lift {r N : ℕ} (hr : r ≤ N) (l : List (Fin r)) :
    liftPerm hr l.formPerm = (l.map (prefixEmbedding hr)).formPerm := by
  have hs (x y : Fin r) :
      liftPerm hr (swap x y) = swap (prefixEmbedding hr x) (prefixEmbedding hr y) := by
    apply Equiv.ext
    intro z
    by_cases hz : z.val < r
    · let w : Fin r := ⟨z.val, hz⟩
      have he : prefixEmbedding hr w = z := Fin.ext rfl
      rw [← he, liftPerm, viaEmbeddingHom_apply, viaEmbedding_apply, swap_apply_def, swap_apply_def]
      simp only [(prefixEmbedding hr).injective.eq_iff]
      split_ifs <;> rfl
    · have hne (a : Fin r) : z ≠ prefixEmbedding hr a := by
        intro h
        apply hz
        rw [h]
        exact a.isLt
      rw [liftPerm_fixes hr _ z (by omega), swap_apply_of_ne_of_ne (hne x) (hne y)]
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp [List.formPerm]
    | cons y ys =>
      rw [List.formPerm_cons_cons, map_mul, ih, hs]
      rfl

private theorem pen_net_lift {N r : ℕ} [NeZero N] [NeZero r]
    (hr : r ≤ N) (hfour : 4 ≤ r) (he : r % 2 = 0) (hmod : r % 4 = 2) :
    executeSwaps (penSweep N r) 1 = liftPerm hr (actualU r) := by
  have hm (i : ℕ) (hi : i < r) : prefixEmbedding hr (slot r i) = slot N i := by
    apply Fin.ext
    exact (slot_val hi).trans (slot_val (hi.trans_le hr)).symm
  have hp : penSweep r r = penultimateSweep r := by
    have heq : penItem r r = penultimateItem r := by
      funext i
      simp only [penItem, show r % 4 ≠ 0 by omega, ite_false, penultimateItem]
    rw [penSweep, penultimateSweep, penPartners, heq]
  rw [← show executeSwaps (penSweep r r) 1 = actualU r from congrArg (executeSwaps · 1) hp,
    pen_net hr hfour he, pen_net le_rfl hfour he, map_mul, formPerm_lift, formPerm_lift]
  congr 1
  · rw [initial, initial, List.map_ofFn]
    apply congrArg List.formPerm
    apply congrArg List.ofFn
    funext i
    exact (hm i.val (by have := i.isLt; omega)).symm
  · rw [path, path, List.map_cons, List.map_ofFn, hm _ (by omega)]
    apply congrArg List.formPerm
    apply congrArg (List.cons (slot N (r - 2)))
    apply congrArg List.ofFn
    funext i
    have hi := i.isLt
    simp only [Function.comp_apply, penItem]
    split_ifs <;> rw [hm _ (by omega)]

private theorem two_quotient_lift {N r : ℕ} [NeZero N] [NeZero r]
    (hr : r ≤ N) (hfour : 4 ≤ r) (hmod : r % 4 = 2) :
    evenQuotient hr (by omega) = liftPerm hr (literalZ r) := by
  rw [evenQuotient, pen_net_lift hr hfour (by omega) hmod, evenArray,
    ite_eq_right (by omega : r % 4 ≠ 0), literalZ, zpow_neg, zpow_natCast, map_mul, map_inv,
    map_pow]
  change ((liftPerm hr (actualU r))⁻¹ ^ r) * (liftPerm hr Fin.revPerm)⁻¹ =
    ((liftPerm hr (actualU r)) ^ r)⁻¹ * liftPerm hr Fin.revPerm
  rw [inv_pow, ← map_inv]
  change _ * liftPerm hr Fin.revPerm.symm = _
  rw [Fin.revPerm_symm]

theorem even_orbit_inj {N r : ℕ} [NeZero N] (hr : r ≤ N) (hfour : 4 ≤ r)
    (he : r % 2 = 0) (i j : Fin r) (h :
      (evenQuotient hr (by omega) ^ i.val) (slot N (r-1)) =
      (evenQuotient hr (by omega) ^ j.val) (slot N (r-1))) : i = j := by
  by_cases hm : r % 4 = 0
  · obtain ⟨a, rfl⟩ : ∃ a : ℕ, r = 4 * a + 4 := ⟨r / 4 - 1, by omega⟩
    rw [zero_orbit hr i.val i.isLt, zero_orbit hr j.val j.isLt] at h
    have hv := congrArg Fin.val h
    rw [slot_val ((evenZeroOrder_lt i.isLt).trans_le hr),
      slot_val ((evenZeroOrder_lt j.isLt).trans_le hr)] at hv
    exact Fin.ext (evenZeroOrder_inj i.isLt j.isLt hv)
  · let _ : NeZero r := ⟨by omega⟩
    have hmod : r % 4 = 2 := by omega
    rw [two_quotient_lift hr hfour hmod, ← map_pow, ← map_pow,
      liftPerm_slot hr (by omega), liftPerm_slot hr (by omega)] at h
    have hv := congrArg Fin.val h
    rw [slot_val (((literalZ r ^ i.val) (slot r (r-1))).isLt.trans_le hr),
      slot_val (((literalZ r ^ j.val) (slot r (r-1))).isLt.trans_le hr)] at hv
    exact (top_parking_order_bijective r (by omega) hmod).injective (Fin.ext hv)

end RussoExtremalOdd
