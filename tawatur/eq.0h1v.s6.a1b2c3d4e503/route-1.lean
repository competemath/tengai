import Tengai.Combinatorics.Sums

/-!
# Alternate Route 1 for `Tengai.Combinatorics.sum_first_odds`: Gauss's Sum Bridge

Distilled from `competemath/tenro` (`Tenro/Bridge/GaussOdd.lean`): splits the odd sum into
`2 * triSum k + (k + 1)` and substitutes `gauss_tri_sum`.
-/

namespace Tawatur.OddSumGauss

open Tengai.Combinatorics

theorem odd_sum_succ_via_gauss (k : Nat) : oddSum (k + 1) = (k + 1) * (k + 1) := by
  have hsplit := odd_sum_eq_two_tri_add k
  have hg := gauss_tri_sum k
  rw [hsplit, hg]
  grind

theorem sum_first_odds (n : Nat) : oddSum n = n * n := by
  match n with
  | 0 => exact odd_sum_zero
  | k + 1 => exact odd_sum_succ_via_gauss k

end Tawatur.OddSumGauss
