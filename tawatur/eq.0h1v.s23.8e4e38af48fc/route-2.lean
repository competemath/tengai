import Tengai.Combinatorics.Binomial

namespace Tawatur.BinomRowPow2SumGeom

open Tengai.Arithmetic
open Tengai.Combinatorics

theorem binom_row_eq_pow2_sum_plus_one (n : Nat) :
    binomRowSum n = pow2Sum n + 1 := by
  induction n with
  | zero =>
    rw [binom_row_sum_zero, pow2_sum_zero]
  | succ m ih =>
    rw [binom_row_sum_succ, ih, pow2_sum_succ, ← pow2_sum_eq m]
    omega

theorem binom_row_sum_eq_pow_two (n : Nat) : binomRowSum n = powNat 2 n := by
  rw [binom_row_eq_pow2_sum_plus_one n, pow2_sum_eq n]

end Tawatur.BinomRowPow2SumGeom
