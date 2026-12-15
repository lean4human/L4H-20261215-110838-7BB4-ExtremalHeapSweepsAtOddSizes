import Target
import D5.S3.Combinatorics.Permutation.RussoHeapLowerSweep

namespace RussoExtremalOdd

open Equiv Equiv.Perm
open D5.S3.Combinatorics.Permutation.RussoHeapLowerSweep

private theorem scan_eq {n : ℕ} (w : List (Fin n × Fin n)) (p : Perm (Fin n)) :
    russoOddScanStates p w = sweepStates w p := by
  induction w generalizing p with
  | nil => rfl
  | cons z w ih =>
    rw [russoOddScanStates, ih]
    simp only [sweepStates, List.scanl_cons]
    rfl

theorem net_eq {n : ℕ} (s : RussoOddSchedule n) (k : ℕ) :
    russoOddNet s k = executeSwaps (russoOddSwapWord s k) 1 := rfl

private theorem getLast_scan {n : ℕ} (w : List (Fin n × Fin n)) (p : Perm (Fin n)) :
    (russoOddScanStates p w).getLast? = some (w.foldl russoOddPerformSwap p) := by
  rw [scan_eq]
  exact List.getLast?_scanl

theorem array_last {n : ℕ} (s : RussoOddSchedule n) (k : ℕ) :
    (russoOddArrays s k).getLast? = some (russoOddNet s k).symm := by
  rw [russoOddArrays, List.getLast?_map, getLast_scan]
  rfl

theorem swaps_ascending {n : ℕ} (s : RussoOddSchedule n) (hlegal : RussoOddLegal s)
    (k : ℕ) (w : Fin n × Fin n) (hw : w ∈ russoOddSwapWord s k) : w.1.val < w.2.val := by
  induction k with
  | zero => simp [russoOddSwapWord] at hw
  | succ k ih =>
    rw [russoOddSwapWord] at hw
    split at hw
    next hk =>
      rcases List.mem_append.mp hw with hw | hw
      · exact ih hw
      · obtain ⟨p, hp, hw⟩ := List.mem_flatMap.mp hw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact (hlegal ⟨k + 1, hk⟩ (Nat.succ_pos k)).2 p hp
        · exact ih hw
    next => simp at hw

private theorem scan_length {n : ℕ} (w : List (Fin n × Fin n)) (p : Perm (Fin n)) :
    (russoOddScanStates p w).length = w.length + 1 := by
  rw [scan_eq]
  exact List.length_scanl

private theorem get_state_step {n : ℕ} (w : List (Fin n × Fin n)) (p : Perm (Fin n)) (i : ℕ) :
    (russoOddScanStates p w)[i + 1]? =
      ((russoOddScanStates p w)[i]?).bind
        (fun q => w[i]?.map (fun ab => russoOddPerformSwap q ab)) := by
  rw [scan_eq]
  exact List.getElem?_succ_scanl

theorem array_step {n : ℕ} (s : RussoOddSchedule n) (k : ℕ) (i : ℕ)
    (hi : i + 1 < (russoOddArrays s k).length) :
    ∃ a b : Perm (Fin n), ∃ p q : Fin n,
      (russoOddArrays s k)[i]? = some a ∧ (russoOddArrays s k)[i + 1]? = some b ∧
      (russoOddSwapWord s k)[i]? = some (p,q) ∧ b = (swap p q).trans a := by
  let w := russoOddSwapWord s k
  let states := russoOddScanStates (Equiv.refl (Fin n)) w
  have hlen : states.length = w.length + 1 := scan_length _ _
  have hi' : i + 1 < states.length := by simpa [russoOddArrays, states, w] using hi
  have hw : i < w.length := by omega
  have hs : i < states.length := by omega
  let a := states[i]
  let p := w[i].1
  let q := w[i].2
  have ha : states[i]? = some a := List.getElem?_eq_getElem hs
  have hw' : w[i]? = some (p, q) := by rw [List.getElem?_eq_getElem hw]
  have hb : states[i + 1]? = some (russoOddPerformSwap a (p, q)) := by
    rw [show states[i + 1]? = (states[i]?).bind
      (fun s => w[i]?.map (fun ab => russoOddPerformSwap s ab)) from get_state_step w _ i, ha, hw']
    rfl
  refine ⟨a.symm, (russoOddPerformSwap a (p, q)).symm, p, q, ?_, ?_, hw', ?_⟩
  · simpa [russoOddArrays, states, w] using congrArg (Option.map (fun s : Perm (Fin n) => s.symm)) ha
  · simpa [russoOddArrays, states, w] using congrArg (Option.map (fun s : Perm (Fin n) => s.symm)) hb
  · apply Equiv.ext
    intro x
    change a.symm ((swap p q).symm x) = a.symm (swap p q x)
    rw [symm_swap]

theorem complete_arrays {n : ℕ} (s : RussoOddSchedule n) (k : ℕ) (hlegal : RussoOddLegal s)
    (hprefix : PrefixSweep n (russoOddSwapWord s k)) :
    RussoOddSingleSwapSweep (russoOddArrays s k) := by
  classical
  let w := russoOddSwapWord s k
  let out := russoOddArrays s k
  have hnd : out.Nodup := by
    unfold out russoOddArrays
    rw [scan_eq]
    exact hprefix.nodup.map (fun a b h => by simpa using congrArg Equiv.symm h)
  have hmem (a : Perm (Fin n)) : a ∈ out := by
    unfold out russoOddArrays
    rw [scan_eq]
    refine List.mem_map.mpr ⟨a.symm, (hprefix.mem_iff _).mpr ?_, Equiv.symm_symm _⟩
    intro x hx
    exact (Nat.not_le_of_lt x.isLt hx).elim
  have hall : out.toFinset = Finset.univ :=
    Finset.eq_univ_of_forall fun a => List.mem_toFinset.mpr (hmem a)
  have hcard : out.length = n.factorial := by
    rw [← List.toFinset_card_of_nodup hnd, hall, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  refine ⟨?_, hcard, hnd, hmem, ?_⟩
  · cases h : russoOddSwapWord s k <;> simp [russoOddArrays, h, russoOddScanStates]
  · intro i hi
    obtain ⟨a,b,p,q,ha,hb,hw,hb'⟩ := array_step s k i hi
    have hlt := swaps_ascending s hlegal k (p,q) (List.mem_of_getElem? hw)
    exact ⟨a,b,p,q,fun he => (ne_of_lt hlt) (congrArg Fin.val he),ha,hb,hb'⟩

end RussoExtremalOdd
