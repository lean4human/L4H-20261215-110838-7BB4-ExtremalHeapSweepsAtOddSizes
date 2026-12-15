import Target
import D5.S3.Combinatorics.Permutation.RussoHeapLowerSweep

open Equiv Equiv.Perm
open D5.S3.Combinatorics.Permutation.RussoHeapLowerSweep

open private blockStarts parking_inverse parkingPartner_eq prefixSweep_ordered
  from D5.S3.Combinatorics.Permutation.RussoHeapLowerSweep

namespace RussoExtremalOdd

theorem extend_prefix {N k : ℕ} [NeZero N] (hk : k < N)
    {lower : List (Fin N × Fin N)} (hlower : PrefixSweep k lower) (e : ℕ → Fin N)
    (he : ∀ j < k, (e j).val < k)
    (hinj : ∀ i ≤ k, ∀ j ≤ k, parked (slot N k) e i = parked (slot N k) e j → i = j) :
    let partners := parkingPartner (executeSwaps lower 1) (slot N k) e
    PrefixSweep (k + 1) (orderedSweep lower (slot N k) partners k) ∧
      ∀ j < k, (partners j).val < k := by
  let C := executeSwaps lower 1
  let top := slot N k
  let partners := parkingPartner C top e
  have hC := prefixNet_fixes hlower
  have htop : top.val = k := slot_val hk
  have hfix : C top = top := hC _ htop.ge
  have hpartners : ∀ j < k, (partners j).val < k := by
    intro j hj
    have hnot : e j ∉ path top e j := by
      rw [path, List.mem_cons, List.mem_ofFn]
      rintro (h | ⟨i, h⟩)
      · have heq := hinj (j + 1) (by omega) 0 (by omega) h
        omega
      · have heq := hinj (i.val + 1) (by have := i.isLt; omega) (j + 1) (by omega) h
        have := i.isLt
        omega
    change (parkingPartner C top e j).val < k
    rw [parkingPartner_eq C top e hfix j hnot]
    have hp (i : ℕ) (x : Fin N) (hx : k ≤ x.val) : (C ^ i) x = x := by
      induction i with
      | zero => rfl
      | succ i ih => rw [pow_succ', mul_apply, ih, hC x hx]
    by_contra! hbad
    have h := hp (j + 1) ((C ^ (j + 1)) (e j)) hbad
    have heq := (C ^ (j + 1)).injective h
    have := he j hj
    rw [← heq] at hbad
    omega
  refine ⟨prefixSweep_ordered hk hlower hpartners ?_, hpartners⟩
  intro i hi j hj h
  rw [parking_inverse, parking_inverse] at h
  exact hinj i hi j hj h

theorem path_formPerm_eq {N r : ℕ} (Q : Perm (Fin N)) (label : Fin r → Fin N)
    (hl : Function.Injective label) (hval : ∀ i, (label i).val < r)
    (hstep : ∀ (i : ℕ) (hi : i < r),
      Q (label ⟨i, hi⟩) = label ⟨(i + 1) % r, Nat.mod_lt _ (by omega)⟩)
    (hfix : FixesOutside r Q) :
    (List.ofFn label).formPerm = Q := by
  have hs : Function.Surjective (fun i => (⟨(label i).val, hval i⟩ : Fin r)) :=
    Finite.surjective_of_injective (fun _ _ h => hl (Fin.ext (congrArg (fun x : Fin r => x.val) h)))
  apply Equiv.ext
  intro x
  by_cases hx : x.val < r
  · obtain ⟨i, hi⟩ := hs ⟨x.val, hx⟩
    have he : label i = x := Fin.ext (congrArg (fun x : Fin r => x.val) hi)
    rw [← he]
    have hr : i.val < (List.ofFn label).length := by simp
    have h := List.formPerm_apply_getElem (List.ofFn label)
      (List.nodup_ofFn_ofInjective hl) i.val hr
    simpa only [List.getElem_ofFn, List.length_ofFn, Fin.eta, hstep] using h
  · rw [List.formPerm_apply_of_notMem, hfix x (by omega)]
    intro h
    obtain ⟨i, he⟩ := List.mem_ofFn.mp h
    have hh := hval i
    rw [he] at hh
    omega

private theorem blockStarts_eq {N : ℕ} (C : Perm (Fin N)) (top : Fin N)
    (partners : ℕ → Fin N) (k : ℕ) :
    russoOddBlockStarts C top 1 (List.ofFn (fun i : Fin k => partners i.val)) =
      List.ofFn (fun i : Fin (k + 1) => blockStarts C top partners i.val) := by
  have aux (start : Perm (Fin N)) (offset len : ℕ)
      (hs : start = blockStarts C top partners offset) :
      russoOddBlockStarts C top start (List.ofFn (fun i : Fin len => partners (offset + i.val))) =
        List.ofFn (fun i : Fin (len + 1) => blockStarts C top partners (offset + i.val)) := by
    induction len generalizing start offset with
    | zero => simp [List.ofFn_succ, russoOddBlockStarts, hs]
    | succ len ih =>
      rw [List.ofFn_succ, List.ofFn_succ]
      simp only [russoOddBlockStarts, Fin.val_zero, Nat.add_zero, Fin.val_succ, hs]
      congr 1
      have he := ih (russoOddPerformSwap ((blockStarts C top partners offset).trans C)
        (partners offset, top)) (offset + 1) (by
          rw [blockStarts]
          change swap (partners offset) top * (C * blockStarts C top partners offset) = _
          rw [mul_assoc])
      simpa only [Nat.add_right_comm offset 1, Nat.add_assoc] using he
  simpa only [Nat.zero_add] using aux 1 0 k rfl

theorem parking_row_eq {N : ℕ} (s : RussoOddSchedule N) (top : Fin N)
    (C : Perm (Fin N)) (hC : russoOddNet s (top.val - 1) = C) (e : ℕ → Fin N)
    (hrow : s top.val = List.ofFn (fun i : Fin top.val => parkingPartner C top e i.val)) :
    russoOddParking s top = (List.range (top.val + 1)).map (fun i => (parked top e i).val) := by
  rw [russoOddParking, hC, hrow]
  change (russoOddBlockStarts C top 1 _).map _ = _
  rw [blockStarts_eq]
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have hv : i < top.val + 1 := by simpa using hj
    simp only [List.getElem_map, List.getElem_ofFn, List.getElem_range]
    exact congrArg Fin.val (parking_inverse C top e i)

theorem word_next {N k : ℕ} [NeZero N] (hk : 0 < k) (hkN : k < N)
    (s : RussoOddSchedule N) (partners : ℕ → Fin N)
    (hrow : s k = List.ofFn (fun i : Fin k => partners i.val)) :
    russoOddSwapWord s k = orderedSweep (russoOddSwapWord s (k - 1)) (slot N k) partners k := by
  have hslot : (⟨k, hkN⟩ : Fin N) = slot N k := Fin.ext (slot_val hkN).symm
  have hrec : russoOddSwapWord s k = russoOddSwapWord s (k - 1) ++
      (s k).flatMap (fun p => (p, ⟨k, hkN⟩) :: russoOddSwapWord s (k - 1)) := by
    obtain ⟨k, rfl⟩ : ∃ t : ℕ, k = t + 1 := ⟨k - 1, by omega⟩
    simp [russoOddSwapWord, hkN]
  rw [hrec, hrow, hslot]
  generalize russoOddSwapWord s (k - 1) = lower
  generalize slot N k = top
  clear hk hkN hrow hslot hrec s
  induction k with
  | zero => simp [orderedSweep]
  | succ k ih =>
    rw [orderedSweep, List.ofFn_succ', List.concat_eq_append, List.flatMap_append, ← List.append_assoc]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Fin.val_last]
    simpa only [Fin.val_castSucc] using congrArg (fun w => w ++ (partners k, top) :: lower) ih

end RussoExtremalOdd
