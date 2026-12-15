import EvenOrbit

open Equiv Equiv.Perm
open D5.S3.Combinatorics.Permutation.RussoHeapLowerSweep

namespace RussoExtremalOdd

private theorem fix_pow {N r : ℕ} (Q : Perm (Fin N)) (hfix : FixesOutside r Q) (i : ℕ) :
    FixesOutside r (Q ^ i) := by
  intro x hx
  induction i with
  | zero => rfl
  | succ i ih => rw [pow_succ', mul_apply, ih, hfix x hx]

private theorem fix_inverse {N r : ℕ} (Q : Perm (Fin N)) (hfix : FixesOutside r Q) :
    FixesOutside r Q.symm := by
  intro x hx
  apply Q.injective
  rw [apply_symm_apply, hfix x hx]

private theorem orbit_lt {N r : ℕ} (Q : Perm (Fin N)) (hfix : FixesOutside r Q) (top : Fin N)
    (htop : top.val < r) (i : ℕ) : ((Q ^ i) top).val < r := by
  by_contra! h
  have hf := fix_pow Q hfix i _ h
  have he := (Q ^ i).injective hf
  rw [← he] at h
  omega

private theorem formPerm_orbit {N r : ℕ} (hr : 0 < r) (Q : Perm (Fin N)) (hfix : FixesOutside r Q)
    (t : Fin N) (ht : t.val < r) (h : Function.Injective (fun i : Fin r => (Q ^ i.val) t)) :
    (List.ofFn fun i : Fin r => (Q ^ i.val) t).formPerm = Q := by
  let label := fun i : Fin r => (Q ^ i.val) t
  have hlabel (i : Fin r) : (label i).val < r := orbit_lt Q hfix t ht i.val
  have hs : Function.Surjective (fun i => (⟨(label i).val, hlabel i⟩ : Fin r)) :=
    Finite.surjective_of_injective (fun _ _ he => h (Fin.ext (congrArg (fun x : Fin r => x.val) he)))
  refine path_formPerm_eq Q label h hlabel (fun i hi => ?_) hfix
  by_cases he : i + 1 < r
  · simp [label, Nat.mod_eq_of_lt he, pow_succ', mul_apply]
  · have hl : i + 1 = r := by omega
    obtain ⟨j, hj⟩ := hs ⟨(Q (label ⟨i, hi⟩)).val, by
      simpa only [label, pow_succ', mul_apply] using orbit_lt Q hfix t ht (i + 1)⟩
    have h' : label j = Q (label ⟨i, hi⟩) :=
      Fin.ext (congrArg (fun x : Fin r => x.val) hj)
    have hj0 : j.val = 0 := by
      by_contra! hbad
      obtain ⟨d, hd⟩ : ∃ d : ℕ, j.val = d + 1 := ⟨j.val - 1, by omega⟩
      have hd' : d < r := by have := j.isLt; omega
      change (Q ^ j.val) t = Q ((Q ^ i) t) at h'
      rw [hd, pow_succ', mul_apply] at h'
      have hh := congrArg Fin.val (h (a₁ := ⟨d, hd'⟩) (a₂ := ⟨i, hi⟩) (Q.injective h'))
      have := j.isLt
      simp only at hh
      omega
    rw [← h']
    congr 1
    apply Fin.ext
    simp [hl, hj0]

noncomputable def evenItem {N r : ℕ} [NeZero N] (hr : r ≤ N) (hpos : 2 ≤ r) (j : ℕ) : Fin N :=
  (evenQuotient hr hpos ^ (j + 1)) (slot N (r - 1))

noncomputable def evenPartners {N r : ℕ} [NeZero N] (hr : r ≤ N) (hpos : 2 ≤ r) : ℕ → Fin N :=
  parkingPartner (executeSwaps (penSweep N r) 1) (slot N (r - 1)) (evenItem hr hpos)

theorem even_top_extension {N r : ℕ} [NeZero N] (hr : r ≤ N) (hfour : 4 ≤ r) (he : r % 2 = 0) :
    let s := evenPartners hr (by omega)
    let w := orderedSweep (penSweep N r) (slot N (r - 1)) s (r - 1)
    PrefixSweep r w ∧ (∀ j < r - 1, (s j).val < r - 1) ∧
      executeSwaps w 1 = (evenArray hr (by omega)).symm := by
  let C := executeSwaps (penSweep N r) 1
  let Q := evenQuotient hr (by omega)
  let t := slot N (r - 1)
  let e := evenItem hr (by omega)
  have ht : t.val = r - 1 := slot_val (by omega)
  have hpin := (pen_prefix hr hfour he).1
  have hC : FixesOutside (r - 1) C := prefixNet_fixes hpin
  have hQ : FixesOutside r Q := by
    intro x hx
    have hA : (evenArray hr (by omega)).symm x = x := by
      apply fix_inverse
      exact liftPerm_fixes hr _
      exact hx
    change (C.symm ^ r * (evenArray hr (by omega)).symm) x = x
    rw [mul_apply, hA]
    exact fix_pow C.symm (fix_inverse C hC) r x (by omega)
  have hi : Function.Injective (fun i : Fin r => (Q ^ i.val) t) :=
    fun i j h => even_orbit_inj hr hfour he i j h
  have hpark (i : ℕ) : parked t e i = (Q ^ i) t := by
    cases i <;> rfl
  have hine (j : ℕ) (hj : j < r - 1) : (e j).val < r - 1 := by
    have hb := orbit_lt Q hQ t (by omega) (j + 1)
    have hne : e j ≠ t := fun h => by
      have hc := congrArg Fin.val (hi (a₁ := ⟨j + 1, by omega⟩)
        (a₂ := ⟨0, by omega⟩) h)
      simp only at hc
      omega
    change (e j).val < r at hb
    by_contra! h
    exact hne (Fin.ext (by omega))
  have hp := extend_prefix (by omega : r-1 < N) hpin e hine (by
    intro i hi' j hj h
    rw [hpark, hpark] at h
    exact congrArg Fin.val (hi (a₁ := ⟨i, by omega⟩) (a₂ := ⟨j, by omega⟩) h))
  have hr' : r - 1 + 1 = r := by omega
  have hlist : path t e (r - 1) = List.ofFn (fun i : Fin r => (Q ^ i.val) t) := by
    let l := fun i : Fin (r - 1 + 1) => (Q ^ i.val) t
    have hs : List.ofFn l = List.ofFn (fun i : Fin r => (Q ^ i.val) t) := by
      apply List.ext_getElem
      · simp [hr']
      · intros
        simp only [List.getElem_ofFn, l]
    rw [← hs, List.ofFn_succ]
    rfl
  have hform := formPerm_orbit (by omega) Q hQ t (by omega) hi
  have hnet := executeParkingSweep (penSweep N r) t e (hC t ht.ge) (r - 1)
  dsimp only at hnet
  rw [hlist, hform, hr'] at hnet
  refine ⟨?_, hp.2, ?_⟩
  · simpa only [hr', evenPartners, e] using hp.1
  · change executeSwaps (orderedSweep (penSweep N r) t (parkingPartner C t e) (r-1)) 1 = _
    rw [hnet]
    change C ^ r * ((C⁻¹ ^ r) * (evenArray hr (by omega)).symm) = _
    rw [inv_pow, ← mul_assoc, mul_inv_cancel, one_mul]

end RussoExtremalOdd
