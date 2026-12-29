import Tengai.Combinatorics.Binomial

namespace Tawatur.FaulhaberChooseDecomp

open Tengai.Combinatorics

theorem sq_as_choose_comb (k : Nat) :
    (k + 1) * (k + 1) = 2 * choose (k + 1) 2 + choose (k + 1) 1 := by
  have h2 := two_mul_choose_two (k + 1)
  have h1 := choose_one_right (k + 1)
  have hs : k + 1 - 1 = k := by omega
  rw [hs] at h2
  rw [h2, h1]
  grind

theorem sq_sum_eq_choose_comb (n : Nat) :
    sqSum n = 2 * choose (n + 1) 3 + choose (n + 1) 2 := by
  induction n with
  | zero =>
    rw [sq_sum_zero, choose_gt_zero (by omega), choose_gt_zero (by omega)]
  | succ k ih =>
    rw [sq_sum_succ, ih, sq_as_choose_comb k]
    have c3 : choose (k + 2) 3 = choose (k + 1) 2 + choose (k + 1) 3 := choose_succ_succ (k + 1) 2
    have c2 : choose (k + 2) 2 = choose (k + 1) 1 + choose (k + 1) 2 := choose_succ_succ (k + 1) 1
    rw [c3, c2]
    omega

theorem faulhaber_sq_sum (n : Nat) : 6 * sqSum n = n * (n + 1) * (2 * n + 1) := by
  rw [sq_sum_eq_choose_comb n]
  have hdist : 6 * (2 * choose (n + 1) 3 + choose (n + 1) 2) =
      2 * (6 * choose (n + 1) 3) + 3 * (2 * choose (n + 1) 2) := by grind
  rw [hdist, six_mul_choose_three_succ n, two_mul_choose_two (n + 1)]
  if hn0 : n = 0 then
    subst hn0; rfl
  else
    let m := n - 1
    have hm : n = m + 1 := by omega
    have hs1 : n - 1 = m := rfl
    have hs2 : n + 1 - 1 = n := by omega
    rw [hs1, hs2, hm]
    grind

end Tawatur.FaulhaberChooseDecomp
