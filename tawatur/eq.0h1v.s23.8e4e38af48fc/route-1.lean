import Tengai.Combinatorics.Binomial

namespace Tawatur.BinomRowPartialDouble

open Tengai.Arithmetic
open Tengai.Combinatorics

theorem partial_self_zero : rowChoosePartial 0 0 = powNat 2 0 := by
  rw [row_choose_partial_zero, choose_zero_right]
  have hp_add := pow_nat_add 2 0 1
  have h01 : 0 + 1 = 1 := rfl
  rw [h01, pow_nat_one 2] at hp_add
  omega

theorem partial_self_step (m : Nat) :
    rowChoosePartial (m + 1) (m + 1) = powNat 2 1 * rowChoosePartial m m := by
  rw [row_choose_succ_double m m, choose_gt_zero (by omega), pow_nat_one]
  omega

theorem partial_self_eq_pow (n : Nat) : rowChoosePartial n n = powNat 2 n := by
  induction n with
  | zero => exact partial_self_zero
  | succ m ih =>
    rw [partial_self_step m, ih, ← pow_nat_add 2 1 m]
    have hc : 1 + m = m + 1 := by omega
    rw [hc]

theorem binom_row_sum_eq_pow_two (n : Nat) : binomRowSum n = powNat 2 n := by
  rw [binom_row_sum_def n]
  exact partial_self_eq_pow n

end Tawatur.BinomRowPartialDouble
