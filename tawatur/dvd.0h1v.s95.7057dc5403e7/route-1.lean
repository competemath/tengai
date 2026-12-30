import Tengai.Combinatorics.Binomial

namespace Tawatur.SixConsecChoose

open Tengai.Arithmetic
open Tengai.Combinatorics

theorem consec_triple_comm (n : Nat) :
    n * (n + 1) * (n + 2) = (n + 2) * (n + 1) * n := by
  grind

theorem consec_triple_eq_six_choose (n : Nat) :
    n * (n + 1) * (n + 2) = 6 * choose (n + 2) 3 := by
  rw [consec_triple_comm n]
  have hc := six_mul_choose_three_succ (n + 1)
  have hs : n + 1 - 1 = n := by omega
  rw [hs] at hc
  exact hc.symm

theorem dvd_six_consec_prod (n : Nat) : Dvd 6 (n * (n + 1) * (n + 2)) :=
  dvd_of_exists_mul ⟨choose (n + 2) 3, consec_triple_eq_six_choose n⟩

end Tawatur.SixConsecChoose
