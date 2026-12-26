import Tengai.Algebra.Gaussian

/-!
# Alternate Route 2 for `Tengai.Algebra.sum_two_sq_double_mul_to_four`: Constant `SumTwoSq 2` Witness

Chains the concrete witness `sum_two_sq_two` (`2 = 1^2 + 1^2`) with associativity of `Nat` multiplication
and `sum_two_sq_mul`.
-/

namespace Tawatur.SumFourTwoWitness

open Tengai.Algebra

theorem mul_two_assoc (m n : Nat) : 2 * m * n = 2 * (m * n) := by grind

theorem sum_two_sq_two_mul_left {m : Nat} (hm : SumTwoSq m) : SumTwoSq (2 * m) :=
  sum_two_sq_mul sum_two_sq_two hm

theorem sum_two_sq_double_mul_to_four {m n : Nat} (hm : SumTwoSq m) (hn : SumTwoSq n) :
    SumFourSq (2 * (m * n)) := by
  have h2m := sum_two_sq_two_mul_left hm
  have h2mn := sum_two_sq_mul h2m hn
  rw [mul_two_assoc m n] at h2mn
  exact sum_two_sq_to_four h2mn

end Tawatur.SumFourTwoWitness
