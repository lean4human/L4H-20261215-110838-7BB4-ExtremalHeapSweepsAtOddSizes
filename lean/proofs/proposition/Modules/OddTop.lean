import OddQuotient
import TraceBridge

open Equiv Equiv.Perm
open D5.S3.Combinatorics.Permutation.RussoHeapLowerSweep

open private parkingPartner_eq from D5.S3.Combinatorics.Permutation.RussoHeapLowerSweep

namespace RussoExtremalOdd

def desiredArray {n : ℕ} (hn : 3 ≤ n) : Perm (Fin n) :=
  if n % 4 = 1 then Fin.revPerm * swap ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩
  else Fin.revPerm

theorem desiredArray_value {n : ℕ} (hn : 3 ≤ n) (ho : n % 2 = 1) (x : Fin n) :
    (desiredArray hn x).val = russoOddExtremalArrayValue n x.val := by
  have hh : n % 4 ≠ 0 := by omega
  by_cases hm : n % 4 = 1
  · let a : Fin n := ⟨n-2, by omega⟩
    let b : Fin n := ⟨n-1, by omega⟩
    change ((if n % 4 = 1 then Fin.revPerm * swap a b else Fin.revPerm) x).val = _
    rw [ite_eq_left hm, mul_apply]
    rcases eq_or_ne x a with rfl | ha
    · rw [swap_apply_left]
      change n - (n-1) - 1 = russoOddExtremalArrayValue n (n-2)
      simp [russoOddExtremalArrayValue, hm]
      omega
    rcases eq_or_ne x b with rfl | hb
    · rw [swap_apply_right]
      change n - (n-2) - 1 = russoOddExtremalArrayValue n (n-1)
      simp [russoOddExtremalArrayValue, hm, show n - 1 ≠ n - 2 by omega]
      omega
    rw [swap_apply_of_ne_of_ne ha hb]
    change n - x.val - 1 = russoOddExtremalArrayValue n x.val
    have h'a : x.val ≠ n - 2 := fun h => ha (Fin.ext h)
    have h'b : x.val ≠ n - 1 := fun h => hb (Fin.ext h)
    simp [russoOddExtremalArrayValue, hm, h'a, h'b]
    omega
  · rw [desiredArray, ite_eq_right hm]
    change n - x.val - 1 = russoOddExtremalArrayValue n x.val
    simp [russoOddExtremalArrayValue, hh, hm]
    omega

private theorem next_value {n i : ℕ} (hn : 3 ≤ n) (ho : n % 2 = 1) (hi : i < n) :
    russoOddQuotientValue n (russoOddExtremalArrayValue n i) =
      russoOddExtremalArrayValue n ((i + 1) % n) := by
  have hmod0 : n % 4 ≠ 0 := by omega
  rcases eq_or_ne (i + 1) n with he | he
  · rw [he, Nat.mod_self]
    simp only [russoOddQuotientValue, russoOddExtremalArrayValue, hmod0, false_or]
    split_ifs <;> first | contradiction | omega
  · rw [Nat.mod_eq_of_lt (by omega : i + 1 < n)]
    simp only [russoOddQuotientValue, russoOddExtremalArrayValue, hmod0, false_or]
    split_ifs <;> first | contradiction | omega

theorem quotient_formPerm {n : ℕ} (hn : 3 ≤ n) (ho : n % 2 = 1) (lower : Perm (Fin n))
    (hl : ∀ x : Fin n, (lower.symm x).val =
      if x.val = n - 1 then x.val else russoOddExtremalArrayValue (n - 1) x.val) :
    (desiredArray hn).symm.trans (lower.symm ^ n) = (List.ofFn (desiredArray hn)).formPerm := by
  apply Equiv.ext
  intro x
  obtain ⟨i, rfl⟩ := (desiredArray hn).surjective x
  have hn' : i.val < (List.ofFn (desiredArray hn)).length := by simp
  have hstep := List.formPerm_apply_getElem (List.ofFn (desiredArray hn))
    (List.nodup_ofFn_ofInjective (desiredArray hn).injective) i.val hn'
  simp only [List.getElem_ofFn, List.length_ofFn, Fin.eta] at hstep
  rw [hstep]
  apply Fin.ext
  rw [quotient_formula hn ho lower (desiredArray hn) hl (desiredArray_value hn ho),
    desiredArray_value hn ho, desiredArray_value hn ho]
  exact next_value hn ho i.isLt

private theorem desired_start {n : ℕ} (hn : 3 ≤ n) (ho : n % 2 = 1) [NeZero n] :
  desiredArray hn (slot n 0) = slot n (n - 1) := by
  apply Fin.ext
  rw [desiredArray_value hn ho, slot_val (by omega), slot_val (by omega)]
  have h0 : 0 ≠ n - 2 := by omega
  have h1 : 0 ≠ n - 1 := by omega
  simp [russoOddExtremalArrayValue, h0, h1]

private theorem path_eq {n : ℕ} (hn : 3 ≤ n) (ho : n % 2 = 1) [NeZero n] :
    path (slot n (n - 1)) (fun j => desiredArray hn (slot n (j + 1))) (n - 1) =
      List.ofFn (desiredArray hn) := by
  have ht := desired_start hn ho
  let E := fun i : Fin ((n-1)+1) => desiredArray hn (slot n i.val)
  have hEq : List.ofFn E = List.ofFn (desiredArray hn) := by
    apply List.ext_getElem
    · simp; omega
    · intro i h₁ h₂
      simp only [List.getElem_ofFn, E]
      congr 1
      apply Fin.ext
      exact slot_val (by simpa using h₂)
  rw [← hEq, List.ofFn_succ]
  change path _ _ _ = desiredArray hn (slot n 0) :: _
  rw [ht]
  rfl

theorem odd_top_extension {n : ℕ} (hn : 3 ≤ n) (ho : n % 2 = 1) [NeZero n]
    (lower : List (Fin n × Fin n)) (hL : PrefixSweep (n - 1) lower)
    (hArray : ∀ x : Fin n, ((executeSwaps lower 1).symm x).val =
      if x.val = n - 1 then x.val else russoOddExtremalArrayValue (n - 1) x.val) :
    let C := executeSwaps lower 1
    let top := slot n (n - 1)
    let e := fun j => desiredArray hn (slot n (j + 1))
    let partners := parkingPartner C top e
    let swaps := orderedSweep lower top partners (n - 1)
    PrefixSweep n swaps ∧ (∀ j < n - 1, (partners j).val < n - 1) ∧
      (∀ j < n - 1, partners j = (C ^ (j+1)) (e j)) ∧
      executeSwaps swaps 1 = (desiredArray hn).symm := by
  let C := executeSwaps lower 1
  let top := slot n (n - 1)
  let F := desiredArray hn
  let e := fun j => F (slot n (j + 1))
  have hpath : path top e (n - 1) = List.ofFn F := path_eq hn ho
  have he0 : F (slot n 0) = top := desired_start hn ho
  have hei (i : ℕ) : parked top e i = F (slot n i) := by
    cases i with
    | zero => exact he0.symm
    | succ i => rfl
  have hpark (a : ℕ) (ha : a ≤ n - 1) (b : ℕ) (hb : b ≤ n - 1)
      (h : parked top e a = parked top e b) : a = b := by
    rw [hei, hei] at h
    have hv := congrArg Fin.val (F.injective h)
    simpa only [slot_val (by omega : a < n), slot_val (by omega : b < n)] using hv
  have hguard : n - 1 + 1 = n := by omega
  have hprefix := extendParkingSweep hguard hL e hpark
  have hfinal := executeParkingSweep lower top e
    (prefixNet_fixes hL top (by exact_mod_cast (slot_val (by omega : n - 1 < n)).ge)) (n - 1)
  have hfix : C top = top := prefixNet_fixes hL top (by
    change n - 1 ≤ (slot n (n - 1)).val
    rw [slot_val (by omega)])
  refine ⟨?_, hprefix.2, ?_, ?_⟩
  · simpa only [hguard] using hprefix.1
  · intro j hj
    apply parkingPartner_eq C top e hfix j
    rw [path, List.mem_cons, List.mem_ofFn]
    rintro (h | ⟨i, h⟩)
    · have hv := hpark (j + 1) (by omega) 0 (by omega) h
      omega
    · have hv := hpark (i.val + 1) (by have := i.isLt; omega) (j + 1) (by omega) h
      omega
  · dsimp at hfinal
    rw [hpath, hguard, ← quotient_formPerm hn ho C hArray] at hfinal
    rw [hfinal]
    change C ^ n * ((C ^ n)⁻¹ * F.symm) = F.symm
    rw [← mul_assoc, mul_inv_cancel, one_mul]

end RussoExtremalOdd
