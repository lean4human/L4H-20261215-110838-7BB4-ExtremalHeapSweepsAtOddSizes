import Parking
import EvenZeroNet
import OddTop

open Equiv Equiv.Perm
open D5.S3.Combinatorics.Permutation.RussoHeapLowerSweep

open private execute_cyclicSweep cyclic_net_formula rotation_power init_fixes
  from D5.S3.Combinatorics.Permutation.RussoHeapLowerSweep

namespace RussoExtremalOdd

def prefixEmbedding {r N : ℕ} (hr : r ≤ N) : Fin r ↪ Fin N := Fin.castLEEmb hr

noncomputable def liftPerm {r N : ℕ} (hr : r ≤ N) : Perm (Fin r) →* Perm (Fin N) :=
  viaEmbeddingHom (prefixEmbedding hr)

theorem liftPerm_slot {r N x : ℕ} [NeZero r] [NeZero N]
    (hr : r ≤ N) (hx : x < r) (P : Perm (Fin r)) :
    liftPerm hr P (slot N x) = slot N (P (slot r x)).val := by
  have he : (prefixEmbedding hr) (slot r x) = slot N x := by
    apply Fin.ext
    exact (slot_val hx).trans (slot_val (hx.trans_le hr)).symm
  rw [← he, liftPerm, viaEmbeddingHom_apply, viaEmbedding_apply]
  apply Fin.ext
  exact (slot_val ((P (slot r x)).isLt.trans_le hr)).symm

theorem liftPerm_fixes {r N : ℕ} (hr : r ≤ N) (P : Perm (Fin r)) :
    FixesOutside r (liftPerm hr P) := by
  intro x hx
  apply viaEmbedding_apply_of_notMem
  rintro ⟨y, rfl⟩
  exact (Nat.not_le_of_lt y.isLt) hx

noncomputable def evenArray {r N : ℕ} (hr : r ≤ N) (hpos : 2 ≤ r) : Perm (Fin N) :=
  liftPerm hr (if r % 4 = 0 then
    Fin.revPerm * swap ⟨r - 2, by omega⟩ ⟨r - 1, by omega⟩ else Fin.revPerm)

theorem evenArray_value {r N : ℕ} (hr : r ≤ N) (hpos : 2 ≤ r) (he : r % 2 = 0)
    (x : Fin N) : (evenArray hr hpos x).val =
      if x.val < r then russoOddExtremalArrayValue r x.val else x.val := by
  by_cases hx : x.val < r
  · let y : Fin r := ⟨x.val, hx⟩
    have hy : (prefixEmbedding hr) y = x := Fin.ext rfl
    conv_lhs => rw [← hy]
    rw [evenArray, liftPerm, viaEmbeddingHom_apply, viaEmbedding_apply, ite_eq_left hx]
    change ((if r % 4 = 0 then Fin.revPerm * swap _ _ else Fin.revPerm : Perm (Fin r)) y).val = _
    change _ = russoOddExtremalArrayValue r y.val
    rcases eq_or_ne (r % 4) 0 with hm | hm
    · rw [ite_eq_left hm, mul_apply]
      by_cases ha : y.val = r - 2
      · rw [show y = ⟨r - 2, by omega⟩ from Fin.ext ha, swap_apply_left]
        simp [russoOddExtremalArrayValue, hm, Fin.revPerm, Fin.rev]
        omega
      · by_cases hb : y.val = r - 1
        · rw [show y = ⟨r - 1, by omega⟩ from Fin.ext hb, swap_apply_right]
          simp [russoOddExtremalArrayValue, hm, show r - 1 ≠ r - 2 by omega, Fin.revPerm, Fin.rev]
          omega
        · rw [swap_apply_of_ne_of_ne (fun h => ha (congrArg Fin.val h))
            (fun h => hb (congrArg Fin.val h))]
          change r - y.val - 1 = _
          simp [russoOddExtremalArrayValue, hm, ha, hb]
          omega
    · rw [ite_eq_right hm]
      change r - y.val - 1 = _
      simp [russoOddExtremalArrayValue, hm, show r % 4 ≠ 1 by omega]
      omega
  · rw [ite_eq_right hx]
    exact congrArg Fin.val (liftPerm_fixes _ _ x (by omega))

def penItem (N r : ℕ) [NeZero N] (j : ℕ) : Fin N :=
  if r % 4 = 0 then slot N j
  else
    let half := (r - 2) / 2
    slot N (if j < half then j else 3 * half - 1 - j)

theorem penItem_lt {N r j : ℕ} [NeZero N] (hr : r ≤ N) (hfour : 4 ≤ r)
    (he : r % 2 = 0) (hj : j < r - 2) :
    (penItem N r j).val < r - 2 := by
  unfold penItem
  split
  · rwa [slot_val (by omega)]
  · dsimp only
    split
    · rwa [slot_val (by omega)]
    · rw [slot_val (by omega)]
      omega

theorem penItem_inj {N r i j : ℕ} [NeZero N] (hr : r ≤ N) (hfour : 4 ≤ r)
    (he : r % 2 = 0) (hi : i < r - 2) (hj : j < r - 2)
    (h : penItem N r i = penItem N r j) : i = j := by
  have hv := congrArg Fin.val h
  simp only [penItem] at hv
  split_ifs at hv <;> rw [slot_val (by omega), slot_val (by omega)] at hv <;> omega

def penPartners (N r : ℕ) [NeZero N] : ℕ → Fin N :=
  parkingPartner (executeSwaps (cyclicSweep N (r - 3)) 1) (slot N (r - 2)) (penItem N r)

def penSweep (N r : ℕ) [NeZero N] : List (Fin N × Fin N) :=
  orderedSweep (cyclicSweep N (r - 3)) (slot N (r - 2)) (penPartners N r) (r - 2)

theorem pen_prefix {N r : ℕ} [NeZero N] (hr : r ≤ N) (hfour : 4 ≤ r) (he : r % 2 = 0) :
    PrefixSweep (r - 1) (penSweep N r) ∧ (∀ j < r - 2, (penPartners N r j).val < r - 2) := by
  have hcyc := cyclic_prefixSweep N (r - 3) (by omega)
  rw [show r - 3 + 1 = r - 2 by omega] at hcyc
  have hp := extend_prefix (by omega : r - 2 < N) hcyc (penItem N r)
    (fun _ hj => penItem_lt hr hfour he hj)
    (by
      intro i hi j hj hij
      cases i with
      | zero =>
        cases j with
        | zero => rfl
        | succ j =>
          have hv := penItem_lt hr hfour he (show j < r - 2 by omega)
          have h := congrArg Fin.val hij
          change (slot N (r - 2)).val = (penItem N r j).val at h
          rw [slot_val (by omega)] at h
          omega
      | succ i =>
        cases j with
        | zero =>
          have hv := penItem_lt hr hfour he (show i < r - 2 by omega)
          have h := congrArg Fin.val hij
          change (penItem N r i).val = (slot N (r - 2)).val at h
          rw [slot_val (by omega)] at h
          omega
        | succ j =>
          change penItem N r i = penItem N r j at hij
          rw [penItem_inj hr hfour he (by omega) (by omega) hij])
  simpa only [penSweep, penPartners, show r - 2 + 1 = r - 1 by omega] using hp

theorem pen_net {N r : ℕ} [NeZero N] (hr : r ≤ N) (hfour : 4 ≤ r) (he : r % 2 = 0) :
    executeSwaps (penSweep N r) 1 =
      (initial N (r - 2)).formPerm * (path (slot N (r - 2)) (penItem N r) (r - 2)).formPerm := by
  have hc : executeSwaps (cyclicSweep N (r - 3)) 1 = (initial N (r - 2)).formPerm := by
    rw [execute_cyclicSweep, cyclic_net_formula _ (by omega), ite_eq_right (by omega),
      show r - 3 + 1 = r - 2 by omega]
  have hfix : executeSwaps (cyclicSweep N (r - 3)) 1 (slot N (r - 2)) = slot N (r - 2) := by
    rw [hc]
    exact init_fixes (by omega) (slot_val (by omega)).ge
  have h := executeParkingSweep (cyclicSweep N (r - 3)) (slot N (r - 2)) (penItem N r) hfix (r - 2)
  dsimp only at h
  rw [hc, pow_succ, rotation_power (by omega : r - 2 ≤ N), one_mul] at h
  simpa only [penSweep, penPartners, hc] using h

theorem zero_pen_net {N a : ℕ} [NeZero N] (hN : 4 * a + 4 ≤ N) :
    executeSwaps (penSweep N (4 * a + 4)) 1 = evenZeroNet N (4 * a + 2) := by
  let m := 4 * a + 2
  have hm : 4 * a + 4 - 2 = m := by dsimp [m]; omega
  have hpath : path (slot N m) (penItem N (4 * a + 4)) m =
      slot N m :: initial N m := by
    have hmod : (4 * a + 4) % 4 = 0 := by omega
    simp [path, initial, penItem, hmod]
  rw [pen_net hN (by omega) (by omega), hm, hpath, evenZeroNet]
  change (initial N m).formPerm * (slot N m :: initial N m).formPerm =
    (initial N m).formPerm * (initial N (m + 1)).formPerm
  congr 1
  have h : initial N (m + 1) = initial N m ++ [slot N m] := by
    rw [show initial N (m + 1) = List.ofFn (fun i : Fin (m+1) => slot N i.val) by rfl,
      List.ofFn_succ', List.concat_eq_append]
    rfl
  have hn := initial_nodup (by omega : m + 1 ≤ N)
  rw [h] at hn ⊢
  have hrot : (slot N m :: initial N m).rotate 1 = initial N m ++ [slot N m] := by
    simp
  have hn' : (slot N m :: initial N m).Nodup :=
    (List.nodup_rotate (n := 1)).mp (hrot ▸ hn)
  simpa only [hrot] using (List.formPerm_rotate_one _ hn').symm

end RussoExtremalOdd
