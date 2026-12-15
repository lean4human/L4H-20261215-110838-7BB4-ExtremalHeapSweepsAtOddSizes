import Target

namespace RussoExtremalOdd

open Equiv Equiv.Perm

private def lowerArray (n x : ℕ) : ℕ :=
  if x = n - 1 then x else russoOddExtremalArrayValue (n - 1) x

private def inverseOdd (n x : ℕ) : ℕ :=
  if n % 4 = 1 ∧ x = 0 then n - 2
  else if n % 4 = 1 ∧ x = 1 then n - 1
  else n - 1 - x

private theorem inverseOdd_lt {n x : ℕ} (hx : x < n) : inverseOdd n x < n := by
  unfold inverseOdd
  split_ifs <;> omega

private theorem apply_inverseOdd {n x : ℕ} (hn : 3 ≤ n) (hx : x < n)
    (hnodd : n % 2 = 1) :
    russoOddExtremalArrayValue n (inverseOdd n x) = x := by
  have hmod : n % 4 ≠ 0 := by omega
  simp only [russoOddExtremalArrayValue, inverseOdd, hmod, false_or]
  split_ifs <;> omega

private theorem lowerArray_twice {n x : ℕ} (hn : 3 ≤ n) (hx : x < n)
    (hm : n % 4 = 3) :
    lowerArray n (lowerArray n x) = x := by
  have h0 : (n - 1) % 4 ≠ 0 := by omega
  have h1 : (n - 1) % 4 ≠ 1 := by omega
  simp only [lowerArray, russoOddExtremalArrayValue, h0, h1, or_false, ite_false]
  split_ifs <;> omega

private theorem lowerArray_period_four {n x : ℕ} (hn : 5 ≤ n) (hx : x < n)
    (hm : n % 4 = 1) :
    lowerArray n (lowerArray n (lowerArray n (lowerArray n x))) = x := by
  have hm0 : (n - 1) % 4 = 0 := by omega
  have hf (z : ℕ) : lowerArray n z =
      if z = n - 1 then z else if z = n - 3 then 0 else if z = n - 2 then 1
      else n - 2 - z := by
    simp [lowerArray, russoOddExtremalArrayValue, hm0,
      show n - 1 - 2 = n - 3 by omega, show n - 1 - 1 = n - 2 by omega]
  have htop : lowerArray n (n - 1) = n - 1 := by rw [hf, ite_eq_left rfl]
  have hfirst : lowerArray n 0 = n - 2 := by
    rw [hf, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), Nat.sub_zero]
  have hsecond : lowerArray n 1 = n - 3 := by
    rw [hf, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; omega
  have hthird : lowerArray n (n - 3) = 0 := by
    rw [hf, ite_eq_right (by omega), ite_eq_left rfl]
  have hfourth : lowerArray n (n - 2) = 1 := by
    rw [hf, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  rcases eq_or_ne x (n - 1) with rfl | ht
  · simp only [htop]
  rcases eq_or_ne x 0 with rfl | h0
  · rw [hfirst, hfourth, hsecond, hthird]
  rcases eq_or_ne x 1 with rfl | h1
  · rw [hsecond, hthird, hfirst, hfourth]
  rcases eq_or_ne x (n - 3) with rfl | h3
  · rw [hthird, hfirst, hfourth, hsecond]
  rcases eq_or_ne x (n - 2) with rfl | h2
  · rw [hfourth, hsecond, hthird, hfirst]
  have hx' : 2 ≤ x ∧ x < n - 3 := by omega
  have hmids : lowerArray n x = n - 2 - x := by
    rw [hf, ite_eq_right ht, ite_eq_right h3, ite_eq_right h2]
  have hback : lowerArray n (n - 2 - x) = x := by
    rw [hf, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; omega
  have htwice : lowerArray n (lowerArray n x) = x := by rw [hmids, hback]
  rw [htwice, htwice]

private theorem lower_power_reduces {n : ℕ} (hn : 3 ≤ n) (ho : n % 2 = 1)
    (u : Perm (Fin n)) (hu : ∀ x : Fin n, (u x).val = lowerArray n x.val) :
    u ^ n = u := by
  by_cases hm : n % 4 = 3
  · have hpow : u ^ 2 = 1 := by
      apply Equiv.ext
      intro x
      apply Fin.ext
      change ((u ^ 2) x).val = x.val
      rw [pow_two, mul_apply, hu, hu, lowerArray_twice hn x.isLt hm]
    rw [pow_eq_pow_mod n hpow, ho, pow_one]
  · have hm1 : n % 4 = 1 := by omega
    have hpow : u ^ 4 = 1 := by
      apply Equiv.ext
      intro x
      apply Fin.ext
      change ((u ^ 4) x).val = x.val
      simp only [show (4 : ℕ) = 3 + 1 by decide, show (3 : ℕ) = 2 + 1 by decide,
        show (2 : ℕ) = 1 + 1 by decide, pow_succ', pow_zero, one_apply, mul_apply, hu]
      exact lowerArray_period_four (by omega) x.isLt hm1
    rw [pow_eq_pow_mod n hpow, hm1, pow_one]

private theorem lower_after_inverse {n x : ℕ} (hn : 3 ≤ n) (hx : x < n)
    (ho : n % 2 = 1) :
    lowerArray n (inverseOdd n x) = russoOddQuotientValue n x := by
  by_cases hm : n % 4 = 3
  · have hm0 : (n - 1) % 4 ≠ 0 := by omega
    have hm1 : (n - 1) % 4 ≠ 1 := by omega
    simp only [lowerArray, inverseOdd, russoOddExtremalArrayValue, russoOddQuotientValue,
      hm, hm0, hm1, ite_false, or_false, ite_true]
    split_ifs <;> omega
  · have hm1 : n % 4 = 1 := by omega
    have hm0 : (n - 1) % 4 = 0 := by omega
    simp only [lowerArray, inverseOdd, russoOddExtremalArrayValue, russoOddQuotientValue,
      hm0, hm1, true_and, true_or, ite_true]
    split_ifs <;> omega

/-- The inverse of the even lower net composed with the desired odd state advances the
claimed parking cycle. -/
theorem quotient_formula {n : ℕ} (hn : 3 ≤ n) (ho : n % 2 = 1)
    (lower final : Perm (Fin n))
    (hl : ∀ x : Fin n, (lower.symm x).val =
      if x.val = n - 1 then x.val else russoOddExtremalArrayValue (n - 1) x.val)
    (hf : ∀ x : Fin n, (final x).val = russoOddExtremalArrayValue n x.val)
    (x : Fin n) :
    ((final.symm.trans (lower.symm ^ n)) x).val = russoOddQuotientValue n x.val := by
  have hpower := lower_power_reduces hn ho lower.symm hl
  let y : Fin n := ⟨inverseOdd n x.val, inverseOdd_lt x.isLt⟩
  have hyn : final.symm x = y := by
    apply (Equiv.symm_apply_eq _).mpr
    apply Fin.ext
    rw [hf]
    exact (apply_inverseOdd hn x.isLt ho).symm
  rw [hpower, Equiv.trans_apply, hyn, hl]
  exact lower_after_inverse hn x.isLt ho

end RussoExtremalOdd
