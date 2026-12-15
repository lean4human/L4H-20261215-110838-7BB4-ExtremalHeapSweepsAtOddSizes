import Target

namespace RussoExtremalOdd

open Equiv Equiv.Perm Finset
open scoped BigOperators

private theorem sweep_index_sign {n : ℕ} {out : List (Perm (Fin n))}
    (hs : RussoOddSingleSwapSweep out) :
    ∀ j (a : Perm (Fin n)), out[j]? = some a → sign a = (-1 : ℤˣ) ^ j := by
  intro j
  induction j with
  | zero =>
    intro a ha
    have h1 : out[0]? = some (1 : Perm (Fin n)) := by
      simpa only [List.head?_eq_getElem?, Equiv.Perm.one_def] using hs.1
    rw [h1] at ha
    have h := Option.some.inj ha
    rw [← h, Equiv.Perm.sign_one, pow_zero]
  | succ j ih =>
    intro a ha
    have ha' := List.getElem?_eq_some_iff.mp ha
    obtain ⟨b, c, p, q, hpq, hb, hc, hbc⟩ := hs.2.2.2.2 j ha'.1
    rw [ha] at hc
    have h : c = a := (Option.some.inj hc).symm
    rw [h.symm.trans hbc, sign_trans, sign_swap hpq, ih b hb, pow_succ]

theorem last_sign {n : ℕ} (hn : 2 ≤ n) {out : List (Perm (Fin n))}
    (hs : RussoOddSingleSwapSweep out) {last : Perm (Fin n)} (hl : out.getLast? = some last) :
    sign last = -1 := by
  have hlast : out[out.length - 1]? = some last := by
    simpa only [List.getLast?_eq_getElem?] using hl
  rw [sweep_index_sign hs _ _ hlast, hs.2.1]
  have he : 2 ∣ n.factorial := Nat.dvd_factorial (by decide) hn
  obtain ⟨k, hk⟩ := he
  have hnp := Nat.factorial_pos n
  have hp : n.factorial - 1 = (k - 1) * 2 + 1 := by omega
  rw [hp, pow_succ, mul_comm (k - 1) 2, pow_mul, show (-1 : ℤˣ) ^ 2 = 1 by decide, one_pow, one_mul]

private theorem sum_fin_parity (n : ℕ) :
    (∑ j : Fin n, j.val) % 2 = (n / 2) % 2 := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n ih _ =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    change ((∑ j : Fin n, j.val) + n + (n + 1)) % 2 = ((n + 2) / 2) % 2
    have hpair : n + (n + 1) = 2 * n + 1 := by omega
    have hmod : (2 * n + 1) % 2 = 1 := by omega
    have hdiv : (n + 2) / 2 = n / 2 + 1 := by omega
    rw [add_assoc, hpair, Nat.add_mod, ih, hmod, hdiv]
    exact Nat.mod_add_mod _ _ _

private theorem reverse_sign_even {n : ℕ} (hm : n % 4 = 1) :
    sign (Fin.revPerm (n := n)) = 1 := by
  rw [sign_eq_prod_prod_Iio]
  have hc (j : Fin n) :
      ∏ i ∈ Finset.Iio j, (if Fin.revPerm i < Fin.revPerm j then (1 : ℤˣ) else -1) =
        (-1 : ℤˣ) ^ j.val := by
    rw [← Fin.card_Iio j, ← Finset.prod_const]
    exact Finset.prod_congr rfl fun i hi => by
      have hij : i < j := Finset.mem_Iio.mp hi
      have hf : ¬ Fin.revPerm i < Fin.revPerm j := by
        change ¬ i.rev < j.rev
        exact fun h => (not_lt_of_ge hij.le) (Fin.rev_lt_rev.mp h)
      exact ite_eq_right hf
  simp_rw [hc, Finset.prod_pow_eq_pow_sum]
  have hpar := sum_fin_parity n
  have he : 2 ∣ ∑ j : Fin n, j.val := by omega
  obtain ⟨k, hk⟩ := he
  rw [hk, pow_mul, show (-1 : ℤˣ) ^ 2 = 1 by decide, one_pow]

private theorem first_difference {n : ℕ} (p q : Perm (Fin n)) (hne : p ≠ q) :
    ∃ i : Fin n, p i ≠ q i ∧ ∀ j : Fin n, j < i → p j = q j := by
  let diff := Finset.univ.filter fun i => p i ≠ q i
  have hnon : diff.Nonempty := by
    by_contra h
    apply hne
    apply Equiv.ext
    intro i
    by_contra hi
    exact h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let i := diff.min' hnon
  have him : i ∈ diff := Finset.min'_mem diff hnon
  refine ⟨i, (Finset.mem_filter.mp him).2, ?_⟩
  intro j hj
  by_contra hjne
  have hjm : j ∈ diff := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjne⟩
  exact (not_le_of_gt hj) (Finset.min'_le diff j hjm)

private theorem le_reverse_value {n : ℕ} (p : Perm (Fin n)) (i : Fin n)
    (hpre : ∀ j : Fin n, j < i → p j = Fin.revPerm j) :
    (p i).val ≤ n - 1 - i.val := by
  by_contra! h
  let j : Fin n := ⟨n - 1 - (p i).val, by have := (p i).isLt; omega⟩
  have hji : j < i := by
    change n - 1 - (p i).val < i.val
    omega
  have hj : p j = p i := by
    rw [hpre j hji]
    apply Fin.ext
    change n - (n - 1 - (p i).val) - 1 = (p i).val
    have := (p i).isLt
    omega
  exact (ne_of_lt hji) (p.injective hj)

theorem maximum_odd_endpoint {n : ℕ} (hn : 3 ≤ n) (ho : n % 2 = 1)
    (final other : Perm (Fin n)) (hs : sign other = -1)
    (hf : ∀ x : Fin n, (final x).val = russoOddExtremalArrayValue n x.val) :
    RussoOddLexLE other final := by
  have hm : n % 4 = 3 ∨ n % 4 = 1 := by omega
  rcases hm with h3 | h1
  · have hfinal : final = Fin.revPerm := by
      apply Equiv.ext
      intro x
      apply Fin.ext
      rw [hf]
      change russoOddExtremalArrayValue n x.val = n - x.val - 1
      simp [russoOddExtremalArrayValue, h3]
      omega
    rw [hfinal]
    by_cases he : other = Fin.revPerm
    · exact Or.inl he
    obtain ⟨i, hi, hp⟩ := first_difference other Fin.revPerm he
    refine Or.inr ⟨i, hp, ?_⟩
    have hb := le_reverse_value other i hp
    have ht : (Fin.revPerm i).val = n - 1 - i.val := by change n - i.val - 1 = _; omega
    exact lt_of_le_of_ne (ht ▸ hb) (fun h => hi (Fin.ext h))
  · have hne : other ≠ Fin.revPerm (n := n) := by
      intro he
      rw [he, reverse_sign_even h1] at hs
      exact (by decide : (1 : ℤˣ) ≠ -1) hs
    obtain ⟨i, hi, hp⟩ := first_difference other Fin.revPerm hne
    have hbefore (j : Fin n) (hj : j.val < n - 2) : final j = Fin.revPerm j := by
      apply Fin.ext
      rw [hf]
      change russoOddExtremalArrayValue n j.val = n - j.val - 1
      simp [russoOddExtremalArrayValue, h1, show j.val ≠ n - 2 by omega,
        show j.val ≠ n - 1 by omega]
      omega
    by_cases hit : i.val < n - 2
    · refine Or.inr ⟨i, ?_, ?_⟩
      · exact fun j hj => (hp j hj).trans (hbefore j (by omega)).symm
      · rw [hbefore i hit]
        have hb := le_reverse_value other i hp
        have ht : (Fin.revPerm i).val = n - 1 - i.val := by change n - i.val - 1 = _; omega
        exact lt_of_le_of_ne (ht ▸ hb) (fun h => hi (Fin.ext h))
    · let a : Fin n := ⟨n - 2, by omega⟩
      let b : Fin n := ⟨n - 1, by omega⟩
      have hai : a ≤ i := by change n - 2 ≤ i.val; omega
      have hge (x : Fin n) (hx : n - 2 ≤ x.val) : (other x).val ≤ 1 := by
        by_contra! h
        let j : Fin n := ⟨n - 1 - (other x).val, by have := (other x).isLt; omega⟩
        have hji : j < i := by change n - 1 - (other x).val < i.val; omega
        have hja : j.val < n - 2 := by dsimp [j]; omega
        have hval : other j = other x := by
          rw [hp j hji]
          apply Fin.ext
          change n - (n - 1 - (other x).val) - 1 = _
          have := (other x).isLt
          omega
        have hEq := congrArg Fin.val (other.injective hval)
        omega
      have hab : (other a).val ≠ (other b).val := by
        intro h
        have hv := congrArg Fin.val (other.injective (Fin.ext h))
        dsimp [a, b] at hv
        omega
      have hA : (other a).val = 0 := by
        by_contra! h
        have hb := hge b (by dsimp [b]; omega)
        have ha := hge a (by dsimp [a]; omega)
        have haf : (other a).val = 1 := by omega
        have hbf : (other b).val = 0 := by omega
        have hrev : other = Fin.revPerm := by
          apply Equiv.ext
          intro x
          by_cases hx : x.val < n - 2
          · exact hp x (by omega)
          · apply Fin.ext
            change (other x).val = n - x.val - 1
            have hcases : x = a ∨ x = b := by
              have := x.isLt
              exact (show x.val = n - 2 ∨ x.val = n - 1 by omega).imp Fin.ext Fin.ext
            rcases hcases with rfl | rfl
            · rw [haf]; dsimp [a]; omega
            · rw [hbf]; dsimp [b]; omega
        exact hne hrev
      have hB : (other b).val = 1 := by have := hge b (by dsimp [b]; omega); omega
      apply Or.inl
      apply Equiv.ext
      intro x
      by_cases hx : x.val < n - 2
      · exact (hp x (by omega)).trans (hbefore x hx).symm
      · apply Fin.ext
        rw [hf]
        have hcases : x = a ∨ x = b := by
          have := x.isLt
          exact (show x.val = n - 2 ∨ x.val = n - 1 by omega).imp Fin.ext Fin.ext
        rcases hcases with rfl | rfl
        · simp [hA, russoOddExtremalArrayValue, h1, a]
        · simp [hB, russoOddExtremalArrayValue, h1, b, show n - 1 ≠ n - 2 by omega]

end RussoExtremalOdd
