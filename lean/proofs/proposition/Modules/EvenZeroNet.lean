import EvenZeroOrbit
import D5.S3.Combinatorics.Permutation.RussoHeapLowerSweep

open Equiv Equiv.Perm
open D5.S3.Combinatorics.Permutation.RussoHeapLowerSweep
open private mem_initial from D5.S3.Combinatorics.Permutation.RussoHeapLowerSweep

namespace RussoExtremalOdd

def evenZeroNet (N m : ℕ) [NeZero N] : Perm (Fin N) :=
  (initial N m).formPerm * (initial N (m + 1)).formPerm

private theorem init_move {N k i : ℕ} [NeZero N] (hk : k ≤ N) (hi : i < k) :
    (initial N k).formPerm (slot N i) = slot N ((i + 1) % k) := by
  simpa only [initial, pow_one] using
    formPerm_ofFn_pow (slot N) (initial_nodup hk) 1 i hi

private theorem init_fixed {N k i : ℕ} [NeZero N] (hk : k ≤ N) (hi : i < N) (hki : k ≤ i) :
    (initial N k).formPerm (slot N i) = slot N i := by
  apply List.formPerm_apply_of_notMem
  rw [mem_initial hk, slot_val hi]
  omega

private theorem nat_add_mod_eq (u p v : ℕ) : ((u % v) + p) % v = (u + p) % v := by
  rw [Nat.add_mod (u % v) p, Nat.mod_mod, ← Nat.add_mod]

private theorem evenStep {N A i : ℕ} [NeZero N] (hN : 2 * A + 2 ≤ N) (hi : i < A) :
    evenZeroNet N (2 * A) (slot N (2 * i)) = slot N (2 * ((i + 1) % A)) := by
  rw [evenZeroNet, mul_apply, init_move (by omega : 2 * A + 1 ≤ N) (by omega),
    Nat.mod_eq_of_lt (by omega : 2 * i + 1 < 2 * A + 1), init_move (by omega : 2 * A ≤ N) (by omega)]
  congr 1
  by_cases he : i + 1 = A
  · rw [he,Nat.mod_self]
    have h : 2 * i + 1 + 1 = 2 * A := by omega
    rw [h,Nat.mod_self,Nat.mul_zero]
  · rw [Nat.mod_eq_of_lt (by omega : i + 1 < A),
      Nat.mod_eq_of_lt (by omega : 2 * i + 1 + 1 < 2 * A)]
    omega

theorem evenNet_pow {N A i : ℕ} [NeZero N] (hN : 2 * A + 2 ≤ N) (hi : i < A) (p : ℕ) :
    (evenZeroNet N (2 * A) ^ p) (slot N (2 * i)) =
      slot N (2 * ((i + p) % A)) := by
  induction p with
  | zero => simp only [pow_zero, one_apply, Nat.add_zero, Nat.mod_eq_of_lt hi]
  | succ p ih =>
    rw [pow_succ', mul_apply, ih, evenStep hN (Nat.mod_lt _ (by omega)), nat_add_mod_eq, Nat.add_assoc]

private def oddPosition (A i : ℕ) : ℕ :=
  if i = A then 2 * A else 2 * i + 1

private theorem oddStep {N A i : ℕ} [NeZero N] (hN : 2 * A + 2 ≤ N)
    (ha : 0 < A) (hi : i < A + 1) :
    evenZeroNet N (2 * A) (slot N (oddPosition A i)) =
      slot N (oddPosition A ((i + 1) % (A + 1))) := by
  rw [evenZeroNet, mul_apply]
  by_cases he : i = A
  · subst i
    rw [oddPosition, ite_eq_left rfl, init_move (by omega : 2 * A + 1 ≤ N) (by omega), Nat.mod_self,
      init_move (by omega : 2 * A ≤ N) (by omega), Nat.zero_add,
      Nat.mod_eq_of_lt (by omega : 1 < 2 * A), Nat.mod_self, oddPosition, ite_eq_right (by omega)]
  · have hi' : i < A := by omega
    rw [oddPosition, ite_eq_right he, init_move (by omega : 2 * A + 1 ≤ N) (by omega),
      Nat.mod_eq_of_lt (by omega : 2 * i + 1 + 1 < 2 * A + 1),
      Nat.mod_eq_of_lt (by omega : i + 1 < A + 1), oddPosition]
    by_cases hj : i + 1 = A
    · rw [ite_eq_left hj, init_fixed (by omega : 2 * A ≤ N) (by omega) (by omega)]
      congr 1
      omega
    · rw [ite_eq_right hj, init_move (by omega : 2 * A ≤ N) (by omega),
        Nat.mod_eq_of_lt (by omega : 2 * i + 1 + 1 + 1 < 2 * A)]
      congr 1

theorem oddNet_pow {N A i : ℕ} [NeZero N] (hN : 2 * A + 2 ≤ N) (ha : 0 < A)
    (hi : i < A + 1) (p : ℕ) :
    (evenZeroNet N (2 * A) ^ p) (slot N (oddPosition A i)) =
      slot N (oddPosition A ((i + p) % (A + 1))) := by
  induction p with
  | zero => simp only [pow_zero, one_apply, Nat.add_zero, Nat.mod_eq_of_lt hi]
  | succ p ih =>
    rw [pow_succ', mul_apply, ih, oddStep hN ha (Nat.mod_lt _ (by omega)), nat_add_mod_eq, Nat.add_assoc]

theorem evenNet_outside {N A i : ℕ} [NeZero N] (hN : 2 * A + 2 ≤ N) (hi : i < N)
    (hout : 2 * A + 1 ≤ i) :
    evenZeroNet N (2 * A) (slot N i) = slot N i := by
  rw [evenZeroNet, mul_apply, init_fixed (by omega : 2 * A + 1 ≤ N) hi hout,
    init_fixed (by omega : 2 * A ≤ N) hi (by omega)]

def inverseShift (a x : ℕ) : ℕ :=
  if x = 0 then 4 * a + 2 - 4 else if x = 2 then 4 * a else x - 4

private theorem two_cycles_full_power {N A : ℕ} [NeZero N] (hN : 2 * A + 2 ≤ N)
    (hA : 0 < A) (x : ℕ) (hx : x < N) (hne : ¬ (x < 2 * A ∧ x % 2 = 0)) :
    (evenZeroNet N (2 * A) ^ (2 * A + 2)) (slot N x) = slot N x := by
  by_cases hout : 2 * A + 1 ≤ x
  · induction (2 * A + 2) with
    | zero => rfl
    | succ j ih => rw [pow_succ', mul_apply, ih, evenNet_outside hN hx hout]
  · let i := if x = 2 * A then A else x / 2
    have hi : i < A + 1 := by dsimp [i]; split_ifs <;> omega
    have hrepr : oddPosition A i = x := by
      dsimp [i, oddPosition]
      split_ifs <;> omega
    rw [← hrepr, oddNet_pow hN hA hi]
    have hmod : (i + (2 * A + 2)) % (A + 1) = i := by
      rw [show i + (2 * A + 2) = i + (A + 1) * 2 by omega]
      simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
    rw [hmod]

theorem evenZeroNet_inverse {N a x : ℕ} [NeZero N] (hN : 4 * a + 4 ≤ N) (hx : x < N) :
    (evenZeroNet N (4 * a + 2) ^ (4 * a + 4)).symm (slot N x) =
      slot N (if x < 4 * a + 2 ∧ x % 2 = 0 then inverseShift a x else x) := by
  let A := 2 * a + 1
  have hA : 0 < A := by dsimp [A]; omega
  have hsize : 4 * a + 2 = 2 * A := by dsimp [A]; omega
  have hcard : 4 * a + 4 = 2 * A + 2 := by dsimp [A]; omega
  have hN' : 2 * A + 2 ≤ N := by omega
  apply (evenZeroNet N (4 * a + 2) ^ (4 * a + 4)).injective
  rw [apply_symm_apply]
  by_cases hx' : x < 4 * a + 2 ∧ x % 2 = 0
  · rw [ite_eq_left hx']
    let i := x / 2
    have hi : i < A := by dsimp [i, A]; omega
    have hxi : x = 2 * i := by dsimp [i]; omega
    have hmap (j : ℕ) (hj : j < A) :
        (evenZeroNet N (4 * a + 2) ^ (4 * a + 4)) (slot N (2 * j)) =
          slot N (2 * ((j + 2) % A)) := by
      rw [hsize, hcard, evenNet_pow hN' hj]
      have hh : j + (2 * A + 2) = j + 2 + A * 2 := by omega
      rw [hh, Nat.add_mul_mod_self_left]
    by_cases ha : a = 0
    · have hx0 : x = 0 := by omega
      have hz : inverseShift a 0 = 2 * 0 := by simp [inverseShift, ha]
      rw [hx0, hz, hmap 0 hA]
      subst a
      simp [A]
    · have hA3 : 3 ≤ A := by dsimp [A]; omega
      by_cases hx0 : x = 0
      · have he : inverseShift a x = 2 * (A - 2) := by
          rw [hx0, inverseShift, ite_eq_left rfl]
          omega
        rw [he, hmap (A - 2) (by omega), show A - 2 + 2 = A by omega, Nat.mod_self, hx0, Nat.mul_zero]
      · by_cases hx2 : x = 2
        · have he : inverseShift a x = 2 * (A - 1) := by
            rw [hx2, inverseShift, ite_eq_right (by decide), ite_eq_left rfl]
            dsimp [A]
            omega
          rw [he, hmap (A - 1) (by omega), show A - 1 + 2 = 1 + A by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : 1 < A), hx2]
        · have he : inverseShift a x = 2 * (i - 2) := by
            rw [inverseShift, ite_eq_right hx0, ite_eq_right hx2]
            omega
          rw [he, hmap (i - 2) (by omega), show i - 2 + 2 = i by omega,
            Nat.mod_eq_of_lt hi, hxi]
  · rw [ite_eq_right hx', hsize, hcard]
    exact (two_cycles_full_power hN' hA x hx (by simpa [← hsize] using hx')).symm

end RussoExtremalOdd
