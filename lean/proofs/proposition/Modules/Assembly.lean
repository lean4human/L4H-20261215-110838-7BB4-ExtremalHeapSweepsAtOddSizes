import EvenTop
import LexEndpoint

open Equiv Equiv.Perm
open D5.S3.Combinatorics.Permutation.RussoHeapLowerSweep

open private cyclicPartner_lt execute_cyclicSweep cyclic_net_formula
  from D5.S3.Combinatorics.Permutation.RussoHeapLowerSweep

namespace RussoExtremalOdd

noncomputable def lowerPartners (n : ℕ) [NeZero n] (hn : 3 ≤ n) (k : ℕ) : ℕ → Fin n :=
  if 5 ≤ n ∧ k = n - 2 then evenPartners (by omega : n - 1 ≤ n) (by omega)
  else if 5 ≤ n ∧ k = n - 3 then penPartners n (n - 1)
  else cyclicPartner n k

noncomputable def lowerRows (n : ℕ) [NeZero n] (hn : 3 ≤ n) : RussoOddSchedule n :=
  fun k => List.ofFn (fun i : Fin k => lowerPartners n hn k i.val)

noncomputable def finalRows (n : ℕ) [NeZero n] (hn : 3 ≤ n) : RussoOddSchedule n :=
  fun k =>
    if k = n - 1 then
      List.ofFn (fun i : Fin k =>
        parkingPartner (russoOddNet (lowerRows n hn) (n - 2)) (slot n (n - 1))
          (fun j => desiredArray hn (slot n (j + 1))) i.val)
    else lowerRows n hn k

private theorem cyclic_rows {n : ℕ} [NeZero n] (hn : 3 ≤ n) (k : ℕ) (hk : k + 4 ≤ n) :
    lowerRows n hn k = List.ofFn (fun i : Fin k => cyclicPartner n k i.val) := by
  simp [lowerRows, lowerPartners, show k ≠ n - 2 by omega, show k ≠ n - 3 by omega]

private theorem cyclic_word {n : ℕ} [NeZero n] (hn : 3 ≤ n) (k : ℕ) (hk : k + 4 ≤ n) :
    russoOddSwapWord (lowerRows n hn) k = cyclicSweep n k := by
  induction k with
  | zero => rfl
  | succ j ih =>
    rw [word_next (Nat.succ_pos _) (by omega) _ _ (cyclic_rows hn _ hk), cyclicSweep,
      show j + 1 - 1 = j by omega, ih (by omega)]

private theorem pen_word {n : ℕ} [NeZero n] (hn : 5 ≤ n) :
    russoOddSwapWord (lowerRows n (by omega)) (n - 3) = penSweep n (n - 1) := by
  rw [word_next (by omega) (by omega) _ (penPartners n (n - 1)) (by
    simp [lowerRows, lowerPartners, hn, show n - 3 ≠ n - 2 by omega])]
  rw [show n - 3 - 1 = n - 4 by omega, cyclic_word (by omega) _ (by omega), penSweep,
    show n-1-3=n-4 by omega, show n-1-2=n-3 by omega]

private theorem even_word {n : ℕ} [NeZero n] (hn : 5 ≤ n) :
    russoOddSwapWord (lowerRows n (by omega)) (n - 2) =
      orderedSweep (penSweep n (n - 1)) (slot n (n-2))
        (evenPartners (by omega : n - 1 ≤ n) (by omega)) (n-2) := by
  rw [word_next (by omega) (by omega) _ (evenPartners (show n - 1 ≤ n by omega) (by omega)) (by simp [lowerRows, lowerPartners, hn]),
    show n - 2 - 1 = n - 3 by omega, pen_word hn]

private theorem size_three_lower_value (x : Fin 3) :
    (swap (0 : Fin 3) 1 x).val =
      if x.val = 3 - 1 then x.val else russoOddExtremalArrayValue (3 - 1) x.val := by
  fin_cases x <;> rfl

private theorem base_prefix {n : ℕ} [NeZero n] (hn : 3 ≤ n) (ho : n % 2 = 1) :
    PrefixSweep (n - 1) (russoOddSwapWord (lowerRows n hn) (n - 2)) ∧
    ∀ x : Fin n, ((russoOddNet (lowerRows n hn) (n - 2)).symm x).val =
      if x.val = n - 1 then x.val else russoOddExtremalArrayValue (n - 1) x.val := by
  by_cases he : 5 ≤ n
  · have h := even_top_extension (show n - 1 ≤ n by omega) (by omega) (by omega)
    dsimp only at h
    rw [show n - 1 - 1 = n - 2 by omega] at h
    rw [net_eq, even_word he]
    refine ⟨h.1, fun x => ?_⟩
    rw [h.2.2, symm_symm, evenArray_value _ _ (by omega)]
    have hx := x.isLt
    split_ifs <;> omega
  · have h3 : n = 3 := by omega
    subst n
    have hword : russoOddSwapWord (lowerRows 3 (by omega)) 1 = cyclicSweep 3 1 := by
      rw [word_next (by decide) (by decide) _ (cyclicPartner 3 1) (by
        simp [lowerRows, lowerPartners])]
      rfl
    rw [net_eq, hword]
    refine ⟨cyclic_prefixSweep 3 1 (by decide), ?_⟩
    intro x
    have hswap : executeSwaps (cyclicSweep 3 1) 1 = swap 0 1 := by
      rw [execute_cyclicSweep, cyclic_net_formula _ (by decide)]
      change (initial 3 2).formPerm = _
      rfl
    rw [hswap, symm_swap]
    exact size_three_lower_value x

private theorem word_same {n : ℕ} [NeZero n] {s t : RussoOddSchedule n} (k : ℕ)
    (h : ∀ j ≤ k, s j = t j) : russoOddSwapWord s k = russoOddSwapWord t k := by
  induction k with
  | zero => rfl
  | succ j ih =>
    rw [russoOddSwapWord, russoOddSwapWord, h _ (by omega), ih (fun i hi => h i (by omega))]

private theorem word_below {n : ℕ} [NeZero n] (hn : 3 ≤ n) (k : ℕ) (hk : k < n - 1) :
    russoOddSwapWord (finalRows n hn) k = russoOddSwapWord (lowerRows n hn) k := by
  apply word_same
  intro j hj
  simp [finalRows, show j ≠ n - 1 by omega]

private theorem cyclic_values {n k : ℕ} [NeZero n] (hk : 1 ≤ k) (hkn : k < n) :
    (List.ofFn (fun i : Fin k => cyclicPartner n k i.val)).map Fin.val = russoOddCyclicPartners k := by
  apply List.ext_getElem
  · simp [russoOddCyclicPartners]
  · intro i hi hj
    have hi' : i < k := by simpa using hi
    simp only [List.getElem_map, List.getElem_ofFn, russoOddCyclicPartners, List.getElem_range, cyclicPartner]
    rw [slot_val (by split_ifs <;> omega)]
    split_ifs <;> omega

private theorem pen_values {n r : ℕ} [NeZero n] (hr : r ≤ n) (hfour : 4 ≤ r) (he : r % 2 = 0) :
    (List.range (r - 2 + 1)).map
      (fun i => (parked (slot n (r - 2)) (penItem n r) i).val) =
      russoOddEvenPenultimateParking r := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  change (slot n (r-2)).val :: (List.range (r-2)).map (fun i => (penItem n r i).val) = _
  rw [slot_val (by omega), russoOddEvenPenultimateParking]
  congr 1
  by_cases hm : r % 4 = 0
  · rw [ite_eq_left hm]
    apply List.ext_getElem
    · simp
    · intro i hi hj
      have hib : i < r - 2 := by simpa using hj
      simp only [List.getElem_map, List.getElem_range, penItem, hm, ite_true, slot_val (by omega : i < n)]
  · rw [ite_eq_right hm]
    apply List.ext_getElem
    · simp; omega
    · intro i hi hj
      have hi' : i < r - 2 := by simpa using hi
      simp only [List.getElem_map, List.getElem_range, penItem, hm, ite_false]
      by_cases hb : i < (r - 2) / 2
      · rw [ite_eq_left hb, slot_val (by omega), List.getElem_append_left (by simpa using hb),
          List.getElem_range]
      · rw [ite_eq_right hb, slot_val (by omega), List.getElem_append_right (by simpa using Nat.le_of_not_gt hb),
          List.getElem_map, List.getElem_range, List.length_range]
        omega

theorem full_result (n : ℕ) (hn : 3 ≤ n) (ho : n % 2 = 1) :
    let top : Fin n := ⟨n - 1, by omega⟩
    ∃ s : RussoOddSchedule n, ∃ final : Equiv.Perm (Fin n),
      let out := russoOddArrays s top.val
      let lower := russoOddNet s (n - 2)
      let quotient := final.symm.trans (lower.symm ^ n)
      RussoOddLegal s ∧
      (∀ k : ℕ, 1 ≤ k → k + 4 ≤ n → (s k).map Fin.val = russoOddCyclicPartners k) ∧
      (∀ h : 5 ≤ n, russoOddParking s ⟨n - 3, by omega⟩ = russoOddEvenPenultimateParking (n - 1)) ∧
      (∀ x : Fin n, (lower.symm x).val =
        if x.val = top.val then x.val else russoOddExtremalArrayValue (n - 1) x.val) ∧
      (∀ h : 5 ≤ n,
        let evenTop : Fin n := ⟨n - 2, by omega⟩
        let evenQuotient := lower.trans ((russoOddNet s (n - 3)).symm ^ (n - 1))
        russoOddParking s evenTop =
          (List.range (n - 1)).map (fun i => ((evenQuotient ^ i) evenTop).val)) ∧
      (∀ x : Fin n, (quotient x).val = russoOddQuotientValue n x.val) ∧
      russoOddParking s top = (List.range n).map (russoOddExtremalArrayValue n) ∧
      (∀ i : Fin n, 0 < i.val →
        (s top.val)[i.val - 1]? = some ((lower ^ i.val) (final i))) ∧
      RussoOddSingleSwapSweep out ∧
      (∀ i : ℕ, i + 1 < out.length →
        ∃ a b : Equiv.Perm (Fin n), ∃ p q : Fin n,
          out[i]? = some a ∧ out[i + 1]? = some b ∧
          (russoOddSwapWord s top.val)[i]? = some (p, q) ∧ p.val < q.val ∧
          b = (Equiv.swap p q).trans a) ∧
      out.getLast? = some final ∧
      (russoOddNet s top.val).symm = final ∧
      (∀ x : Fin n, (final x).val = russoOddExtremalArrayValue n x.val) ∧
      ∀ other : List (Equiv.Perm (Fin n)), ∀ last : Equiv.Perm (Fin n),
        RussoOddSingleSwapSweep other → other.getLast? = some last → RussoOddLexLE last final := by
  let _ : NeZero n := ⟨by omega⟩
  let s := finalRows n hn
  let F := desiredArray hn
  let t := slot n (n - 1)
  let e := fun j => F (slot n (j + 1))
  let w := russoOddSwapWord s (n - 2)
  let C := executeSwaps w 1
  have ht : t.val = n - 1 := slot_val (by omega)
  have hword : w = russoOddSwapWord (lowerRows n hn) (n - 2) := word_below hn _ (by omega)
  have hC : russoOddNet s (n - 2) = C := net_eq _ _
  have hl : russoOddNet (lowerRows n hn) (n - 2) = C := by rw [net_eq, ← hword]
  have hb := base_prefix hn ho
  rw [← hword, hl] at hb
  have htop := odd_top_extension hn ho w hb.1 hb.2
  change PrefixSweep n (orderedSweep w t (parkingPartner C t e) (n-1)) ∧
    (∀ j < n-1, (parkingPartner C t e j).val < n-1) ∧
    (∀ j < n-1, parkingPartner C t e j = (C ^ (j+1)) (e j)) ∧
    executeSwaps (orderedSweep w t (parkingPartner C t e) (n-1)) 1 = F.symm at htop
  have hrow : s (n - 1) = List.ofFn (fun i : Fin (n - 1) => parkingPartner C t e i.val) := by
    simp [s, finalRows, hl, t, e, F]
  have hlastword := word_next (by omega : 0 < n-1) (by omega) s _ hrow
  rw [show n - 1 - 1 = n - 2 by omega] at hlastword
  have hnet : (russoOddNet s (n - 1)).symm = F := by
    rw [net_eq, hlastword, htop.2.2.2, symm_symm]
  have hlegal : RussoOddLegal s := by
    intro k hk
    by_cases htk : k.val = n - 1
    · rw [htk, hrow]
      refine ⟨List.length_ofFn, fun p hp => ?_⟩
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
      exact htop.2.1 _ i.isLt
    · simp only [s, finalRows, htk, ite_false, lowerRows]
      refine ⟨List.length_ofFn, fun p hp => ?_⟩
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
      by_cases h5 : 5 ≤ n
      · by_cases h2 : k.val = n - 2
        · simpa [lowerPartners, h5, h2, show n - 1 - 1 = n - 2 by omega] using
            (even_top_extension (show n - 1 ≤ n by omega) (by omega) (by omega)).2.1
              i.val (by have := i.isLt; omega)
        · by_cases h3 : k.val = n - 3
          · simpa [lowerPartners, h5, h2, h3, show n - 3 ≠ n - 2 by omega, show n - 1 - 2 = n - 3 by omega] using
              (pen_prefix (show n - 1 ≤ n by omega) (by omega) (by omega)).2
                i.val (by have := i.isLt; omega)
          · simpa [lowerPartners, h5, h2, h3] using cyclicPartner_lt k.isLt i.isLt
      · simpa [lowerPartners, h5] using cyclicPartner_lt k.isLt i.isLt
  refine ⟨s, F, hlegal, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hnet, desiredArray_value hn ho, ?_⟩
  · intro k hk hkn
    simp only [s, finalRows, show k ≠ n - 1 by omega, ite_false]
    rw [cyclic_rows hn k hkn]
    exact cyclic_values hk (by omega)
  · intro h5
    have hcyc : russoOddNet s (n - 3 - 1) = executeSwaps (cyclicSweep n (n - 4)) 1 := by
      rw [net_eq, word_below hn _ (by omega), cyclic_word hn _ (by omega),
        show n - 3 - 1 = n - 4 by omega]
    have hs : (⟨n - 3, by omega⟩ : Fin n) = slot n (n - 3) :=
      Fin.ext (slot_val (by omega)).symm
    rw [parking_row_eq s _ _ hcyc (penItem n (n - 1)) (by
      simp only [s, finalRows, Fin.val_mk, lowerRows, lowerPartners, h5, true_and,
        show n - 3 ≠ n - 1 by omega, show n - 3 ≠ n - 2 by omega, ite_true, ite_false, penPartners,
        show n - 1 - 3 = n - 4 by omega, show n - 1 - 2 = n - 3 by omega, ← hs])]
    rw [hs, slot_val (by omega : n - 3 < n)]
    simpa only [show n - 1 - 2 = n - 3 by omega] using
      pen_values (show n - 1 ≤ n by omega) (by omega) (by omega)
  · simpa only [hC] using hb.2
  · intro h5
    have hp : russoOddNet s (n-3) = executeSwaps (penSweep n (n-1)) 1 := by
      rw [net_eq, word_below hn _ (by omega), pen_word h5]
    have hU : russoOddNet s (n-2) = (evenArray (show n-1 ≤ n by omega) (by omega)).symm := by
      rw [hC, show C = executeSwaps (russoOddSwapWord (lowerRows n hn) (n-2)) 1 by rw [←hword],
        even_word h5]
      exact (even_top_extension (show n-1 ≤ n by omega) (by omega) (by omega)).2.2
    dsimp only
    have hs : (⟨n - 2, by omega⟩ : Fin n) = slot n (n - 1 - 1) := by
      apply Fin.ext
      change n - 2 = (slot n (n - 1 - 1)).val
      rw [slot_val (by omega)]
      omega
    rw [parking_row_eq s (⟨n - 2, by omega⟩ : Fin n) _
      (by simpa only [show n - 2 - 1 = n - 3 by omega] using hp)
      (evenItem (show n - 1 ≤ n by omega) (by omega)) (by
        simp only [s, finalRows, Fin.val_mk, lowerRows, lowerPartners, h5, true_and,
          show n - 2 ≠ n - 1 by omega, ite_true, ite_false, evenPartners, ← hs])]
    rw [show n - 2 + 1 = n - 1 by omega, hU, hp]
    apply List.map_congr_left
    intro i hi
    rw [hs]
    cases i <;> rfl
  · intro x
    rw [hC]
    exact quotient_formula hn ho C F hb.2 (desiredArray_value hn ho) x
  · have hslot : (⟨n - 1, by omega⟩ : Fin n) = t := Fin.ext ht.symm
    rw [parking_row_eq s _ C (by simpa only [show n - 1 - 1 = n - 2 by omega] using hC)
      e (by simpa only [hslot] using hrow), show n - 1 + 1 = n by omega]
    apply List.map_congr_left
    intro i hi
    have hil := List.mem_range.mp hi
    rw [hslot]
    cases i with
    | zero =>
      simp only [parked, ht, russoOddExtremalArrayValue]
      split_ifs <;> omega
    | succ i =>
      change (F (slot n (i + 1))).val = _
      rw [desiredArray_value hn ho, slot_val (by omega)]
  · intro i hi
    have hi' := i.isLt
    rw [hrow, List.getElem?_eq_getElem (by simp; omega), List.getElem_ofFn, hC,
      htop.2.2.1 _ (by omega), show i.val - 1 + 1 = i.val by omega]
    apply congrArg some
    change (C ^ i.val) (F (slot n (i.val - 1 + 1))) = _
    rw [show i.val - 1 + 1 = i.val by omega]
    rw [show slot n i.val = i from Fin.ext (slot_val i.isLt)]
  · apply complete_arrays s (n - 1) hlegal
    rw [hlastword]
    exact htop.1
  · intro i hi
    obtain ⟨a,b,p,q,ha,hb,hw,hstep⟩ := array_step s (n-1) i hi
    exact ⟨a,b,p,q,ha,hb,hw,swaps_ascending s hlegal (n-1) _ (List.mem_of_getElem? hw),hstep⟩
  · rw [array_last, hnet]
  · intro other last h hlast
    exact maximum_odd_endpoint hn ho F last (last_sign (by omega) h hlast) (desiredArray_value hn ho)

end RussoExtremalOdd
