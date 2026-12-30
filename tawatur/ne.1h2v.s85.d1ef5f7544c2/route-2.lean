import Tengai.Algebra.Gaussian

namespace Tawatur.Sqrt3GaussianNine

open Tengai.Arithmetic
open Tengai.Algebra

theorem descend_by_nine : ∀ s a b : Nat, a + b ≤ s → 0 < b → a * a ≠ 3 * (b * b)
  | 0, a, b, hs, hb, _ => by omega
  | s + 1, a, b, hs, hb, heq => by
    have hs2 : SumTwoSq (a * a) := by
      have hz : a * a = a * a + 0 * 0 := by omega
      rw [hz]; exact sum_two_sq_intro a 0
    have hd3 : Dvd 3 (a * a) := by
      apply dvd_of_mod_zero
      rw [heq, Nat.mul_mod_right]
    have hd9 := sum_two_sq_dvd_three_imp_dvd_nine hs2 hd3
    have hm9 : (a * a) % 9 = 0 := dvd_mod_zero hd9
    have ha3 : a % 3 = 0 := by
      have hm3 : (a * a) % 3 = ((a % 3) * (a % 3)) % 3 := Nat.mul_mod a a 3
      have hz3 : (a * a) % 3 = 0 := by omega
      have hr : a % 3 < 3 := Nat.mod_lt a (by omega)
      if hr0 : a % 3 = 0 then
        exact hr0
      else if hr1 : a % 3 = 1 then
        rw [hr1] at hm3
        omega
      else
        have hr2 : a % 3 = 2 := by omega
        rw [hr2] at hm3
        omega
    let a' := a / 3
    have ha_eq : a = 3 * a' := by have hd := Nat.div_add_mod a 3; omega
    have hb_eq : b * b = 3 * (a' * a') := by
      rw [ha_eq] at heq
      have h9 : (3 * a') * (3 * a') = 3 * (3 * (a' * a')) := by grind
      omega
    have ha'_pos : 0 < a' := by
      if hz : a' = 0 then
        have hb0 : b * b = 0 := by rw [hz] at hb_eq; omega
        have hbp : 1 * 1 ≤ b * b := Nat.mul_le_mul hb hb
        omega
      else omega
    have hsum : b + a' ≤ s := by omega
    exact descend_by_nine s b a' hsum ha'_pos hb_eq

theorem sqrt_three_irrational_nat (a b : Nat) (hb : 0 < b) : a * a ≠ 3 * (b * b) :=
  descend_by_nine (a + b) a b (Nat.le_refl (a + b)) hb

end Tawatur.Sqrt3GaussianNine
