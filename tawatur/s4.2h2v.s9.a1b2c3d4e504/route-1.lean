import Tengai.Algebra.Gaussian

/-!
# Alternate Route 1 for `Tengai.Algebra.sum_two_sq_double_mul_to_four`: Additive 4-Square Decomposition

Avoids Gaussian integers and `sum_two_sq_double`: forms `SumTwoSq (m * n)` and splits
`2 * (m * n) = m * n + m * n` via `sum_two_sq_add_to_four`.
-/

namespace Tawatur.SumFourAdd

open Tengai.Algebra

theorem two_mul_eq_self_add (x : Nat) : x + x = 2 * x := by omega

theorem sum_four_double_of_sum_two {x : Nat} (hx : SumTwoSq x) : SumFourSq (2 * x) := by
  rw [← two_mul_eq_self_add x]
  exact sum_two_sq_add_to_four hx hx

theorem sum_two_sq_double_mul_to_four {m n : Nat} (hm : SumTwoSq m) (hn : SumTwoSq n) :
    SumFourSq (2 * (m * n)) :=
  sum_four_double_of_sum_two (sum_two_sq_mul hm hn)

end Tawatur.SumFourAdd
