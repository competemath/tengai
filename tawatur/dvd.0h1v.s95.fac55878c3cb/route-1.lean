import Tengai.Combinatorics.Binomial

namespace Tawatur.ThreeConsecChoose

open Tengai.Arithmetic
open Tengai.Combinatorics

theorem prod_three_eq_six_choose (n : Nat) :
    n * (n + 1) * (n + 2) = 6 * choose (n + 2) 3 := by
  have hc := six_mul_choose_three_succ (n + 1)
  have hs : n + 1 - 1 = n := by omega
  rw [hs] at hc
  grind

theorem six_choose_eq_three_mul (n : Nat) :
    6 * choose (n + 2) 3 = 3 * (2 * choose (n + 2) 3) := by
  grind

theorem dvd_three_consec_prod (n : Nat) : Dvd 3 (n * (n + 1) * (n + 2)) := by
  rw [prod_three_eq_six_choose n, six_choose_eq_three_mul n]
  exact dvd_of_exists_mul ⟨2 * choose (n + 2) 3, rfl⟩

end Tawatur.ThreeConsecChoose
