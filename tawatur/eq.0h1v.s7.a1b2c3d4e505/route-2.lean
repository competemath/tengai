import Tengai.Combinatorics.Binomial

namespace Tawatur.NicomachusBinomChoose

open Tengai.Combinatorics

theorem four_cube_poly (n : Nat) :
    4 * cubeSum n = (n * (n + 1)) * (n * (n + 1)) := by
  induction n with
  | zero =>
    rw [cube_sum_zero]
  | succ k ih =>
    rw [cube_sum_succ]
    have hmul : 4 * (cubeSum k + (k + 1) * (k + 1) * (k + 1)) =
        4 * cubeSum k + 4 * ((k + 1) * (k + 1) * (k + 1)) := by grind
    rw [hmul, ih]
    grind

theorem two_tri_eq_via_choose (n : Nat) :
    2 * triSum n = n * (n + 1) := by
  rw [← choose_two_succ_eq_tri n]
  have hc := two_mul_choose_two (n + 1)
  have hsub : n + 1 - 1 = n := by omega
  rw [hsub] at hc
  grind

theorem four_tri_sq_poly (n : Nat) :
    4 * (triSum n * triSum n) = (n * (n + 1)) * (n * (n + 1)) := by
  have ht := two_tri_eq_via_choose n
  have h4 : 4 * (triSum n * triSum n) = (2 * triSum n) * (2 * triSum n) := by grind
  rw [h4, ht]

theorem cancel_four_nat {a b : Nat} (h : 4 * a = 4 * b) : a = b := by
  omega

theorem nicomachus_cube_sum (n : Nat) : cubeSum n = triSum n * triSum n := by
  apply cancel_four_nat
  rw [four_cube_poly n, four_tri_sq_poly n]

end Tawatur.NicomachusBinomChoose
