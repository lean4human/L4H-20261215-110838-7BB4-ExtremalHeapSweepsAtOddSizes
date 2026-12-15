import Mathlib

namespace RussoExtremalOdd

/-- Zero-based parking position at each step for even size `4a+4`. -/
def evenZeroOrder (a i : ℕ) : ℕ :=
  if i = 0 then 4 * a + 3
  else if i ≤ 2 * a then
    if i % 2 = 1 then 4 * a + 2 - 4 * ((i + 1) / 2) else 4 * (i / 2) + 1
  else if i ≤ 4 * a then
    if (i - 2 * a) % 2 = 1 then 4 * a - 4 * ((i - 2 * a) / 2)
    else 4 * ((i - 2 * a) / 2 - 1) + 3
  else if i = 4 * a + 1 then 0
  else if i = 4 * a + 2 then 4 * a + 2 else 1

/-- The return permutation after removing the lower sweep. Its nontrivial
correction shifts the even values by two positions in their cycle. -/
def evenZeroArrow (a x : ℕ) : ℕ :=
  if x = 0 then 4 * a + 2
  else if x = 1 then 4 * a + 3
  else if x % 2 = 0 then 4 * a + 3 - x
  else
    if 4 * a + 3 - x = 0 then 4 * a + 2 - 4
    else if 4 * a + 3 - x = 2 then 4 * a else 4 * a + 3 - x - 4

theorem evenZeroOrder_lt {a i : ℕ} (_hi : i < 4 * a + 4) :
    evenZeroOrder a i < 4 * a + 4 := by
  unfold evenZeroOrder
  split_ifs <;> omega

theorem evenZeroOrder_inj {a i j : ℕ} (hi : i < 4 * a + 4) (hj : j < 4 * a + 4)
    (he : evenZeroOrder a i = evenZeroOrder a j) : i = j := by
  unfold evenZeroOrder at he
  split_ifs at he <;> omega

theorem evenZeroOrder_start (a : ℕ) : evenZeroOrder a 0 = 4 * a + 3 := by simp [evenZeroOrder]

private theorem zeroStep_FirstHalf {a i : ℕ} (_ha : 0 < a) (hi : 0 < i) (hle : i < 2 * a) :
    evenZeroArrow a (evenZeroOrder a i) = evenZeroOrder a (i + 1) := by
  by_cases hov : i % 2 = 1
  · have hVal : evenZeroOrder a i = 4 * a + 2 - 4 * ((i + 1) / 2) := by
      simp [evenZeroOrder, Nat.ne_of_gt hi, hle.le, hov]
    have hNext : evenZeroOrder a (i + 1) = 4 * ((i + 1) / 2) + 1 := by
      simp [evenZeroOrder, show i + 1 ≤ 2 * a by omega, show (i + 1) % 2 ≠ 1 by omega]
    rw [hVal, hNext, evenZeroArrow, ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left (by omega)]
    omega
  · have hVal : evenZeroOrder a i = 4 * (i / 2) + 1 := by
      simp [evenZeroOrder, Nat.ne_of_gt hi, hle.le, hov]
    have hNext : evenZeroOrder a (i + 1) = 4 * a + 2 - 4 * ((i + 2) / 2) := by
      simp [evenZeroOrder, show i + 1 ≤ 2 * a by omega, show (i + 1) % 2 = 1 by omega]
      omega
    rw [hVal, hNext, evenZeroArrow, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    omega

private theorem zeroStep_SecondHalf {a i : ℕ} (ha : 0 < a) (hlo : 2 * a < i)
    (hle : i < 4 * a) :
    evenZeroArrow a (evenZeroOrder a i) = evenZeroOrder a (i + 1) := by
  by_cases hov : (i - 2 * a) % 2 = 1
  · have hVal : evenZeroOrder a i = 4 * a - 4 * ((i - 2 * a) / 2) := by
      simp [evenZeroOrder, show i ≠ 0 by omega, show ¬ i ≤ 2 * a by omega, hle.le, hov]
    have hNext : evenZeroOrder a (i + 1) = 4 * ((i + 1 - 2 * a) / 2 - 1) + 3 := by
      simp [evenZeroOrder, show ¬ i + 1 ≤ 2 * a by omega, show i + 1 ≤ 4 * a by omega,
        show (i + 1 - 2 * a) % 2 ≠ 1 by omega]
    rw [hVal, hNext, evenZeroArrow, ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left (by omega)]
    omega
  · have hVal : evenZeroOrder a i = 4 * ((i - 2 * a) / 2 - 1) + 3 := by
      simp [evenZeroOrder, show i ≠ 0 by omega, show ¬ i ≤ 2 * a by omega, hle.le, hov]
    have hNext : evenZeroOrder a (i + 1) = 4 * a - 4 * ((i + 1 - 2 * a) / 2) := by
      simp [evenZeroOrder, show ¬ i + 1 ≤ 2 * a by omega, show i + 1 ≤ 4 * a by omega,
        show (i + 1 - 2 * a) % 2 = 1 by omega]
    rw [hVal, hNext, evenZeroArrow, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    omega

private theorem zeroStep_Boundaries {a i : ℕ} (ha : 0 < a) (_hi : i < 4 * a + 3)
    (hb : i = 0 ∨ i = 2 * a ∨ i = 4 * a ∨ i = 4 * a + 1 ∨ i = 4 * a + 2) :
    evenZeroArrow a (evenZeroOrder a i) = evenZeroOrder a (i + 1) := by
  rcases hb with rfl | rfl | rfl | rfl | rfl
  · rw [evenZeroOrder_start]
    have h1 : evenZeroOrder a 1 = 4 * a + 2 - 4 := by
      simp [evenZeroOrder, show 1 ≤ 2 * a by omega]
    rw [h1, evenZeroArrow, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), Nat.sub_self, ite_eq_left rfl]
  · have hi : evenZeroOrder a (2 * a) = 4 * a + 1 := by
      simp [evenZeroOrder, show a ≠ 0 by omega]
    have hnext : evenZeroOrder a (2 * a + 1) = 4 * a := by
      rw [evenZeroOrder, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
        show 2 * a + 1 - 2 * a = 1 by omega]
      simp
    rw [hi, hnext, evenZeroArrow, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), show 4 * a + 3 - (4 * a + 1) = 2 by omega]
    simp
  · have hi : evenZeroOrder a (4 * a) = 4 * a - 1 := by
      rw [evenZeroOrder, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left le_rfl,
        show 4 * a - 2 * a = 2 * a by omega, ite_eq_right (by omega : (2 * a) % 2 ≠ 1)]
      omega
    have hn : evenZeroOrder a (4 * a + 1) = 0 := by
      rw [evenZeroOrder, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left rfl]
    rw [hi, hn, evenZeroArrow, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), show 4 * a + 3 - (4 * a - 1) = 4 by omega]
    simp
  · have hi : evenZeroOrder a (4 * a + 1) = 0 := by
      rw [evenZeroOrder, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left rfl]
    have hn : evenZeroOrder a (4 * a + 2) = 4 * a + 2 := by
      rw [evenZeroOrder, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_left rfl]
    rw [hi, show 4 * a + 1 + 1 = 4 * a + 2 by omega, hn, evenZeroArrow, ite_eq_left rfl]
  · have hi : evenZeroOrder a (4 * a + 2) = 4 * a + 2 := by
      rw [evenZeroOrder, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_left rfl]
    have hn : evenZeroOrder a (4 * a + 3) = 1 := by
      rw [evenZeroOrder, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [hi, show 4 * a + 2 + 1 = 4 * a + 3 by omega, hn, evenZeroArrow,
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    omega

theorem evenZeroOrder_step {a i : ℕ} (hi : i < 4 * a + 4) :
    evenZeroArrow a (evenZeroOrder a i) = evenZeroOrder a ((i + 1) % (4 * a + 4)) := by
  by_cases h0 : a = 0
  · subst a
    interval_cases i <;> decide
  have ha : 0 < a := by omega
  rcases eq_or_ne (i + 1) (4 * a + 4) with he | he
  · rw [he, Nat.mod_self, evenZeroOrder_start]
    have hlast : evenZeroOrder a i = 1 := by unfold evenZeroOrder; split_ifs <;> omega
    simp [hlast, evenZeroArrow]
  · rw [Nat.mod_eq_of_lt (by omega : i + 1 < 4 * a + 4)]
    by_cases hfirst : 0 < i ∧ i < 2 * a
    · exact zeroStep_FirstHalf ha hfirst.1 hfirst.2
    by_cases hsecond : 2 * a < i ∧ i < 4 * a
    · exact zeroStep_SecondHalf ha hsecond.1 hsecond.2
    exact zeroStep_Boundaries ha (by omega) (by omega)

end RussoExtremalOdd
