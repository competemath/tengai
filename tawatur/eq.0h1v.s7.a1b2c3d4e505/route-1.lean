import Tengai.Combinatorics.Sums

namespace Tawatur.NicomachusTelescope

open Tengai.Combinatorics

theorem tri_zero_from_gauss : triSum 0 = 0 := by
  have hg := gauss_tri_sum 0
  omega

theorem tri_sq_step_via_gauss (k : Nat) :
    triSum (k + 1) * triSum (k + 1) = triSum k * triSum k + (k + 1) * (k + 1) * (k + 1) := by
  have hs := tri_sum_succ k
  have hg := gauss_tri_sum k
  rw [hs]
  have hexp :
      (triSum k + (k + 1)) * (triSum k + (k + 1)) =
        triSum k * triSum k + (2 * triSum k) * (k + 1) + (k + 1) * (k + 1) := by grind
  rw [hexp, hg]
  grind

theorem tri_sq_mono_gauss (k : Nat) : triSum k * triSum k ≤ triSum (k + 1) * triSum (k + 1) := by
  have h := tri_sq_step_via_gauss k
  omega

theorem tri_sq_sub_gauss (k : Nat) :
    triSum (k + 1) * triSum (k + 1) - triSum k * triSum k = (k + 1) * (k + 1) * (k + 1) := by
  have h := tri_sq_step_via_gauss k
  omega

theorem cube_eq_tele_gauss (n : Nat) :
    cubeSum n = teleDiffSum (fun k => triSum k * triSum k) n := by
  induction n with
  | zero =>
    rw [cube_sum_zero, tele_diff_sum_zero]
  | succ k ih =>
    rw [cube_sum_succ, tele_diff_sum_succ, ih, tri_sq_sub_gauss]

theorem nicomachus_cube_sum (n : Nat) : cubeSum n = triSum n * triSum n := by
  rw [cube_eq_tele_gauss n]
  have ht := tele_diff_sum_eq (fun k => triSum k * triSum k) tri_sq_mono_gauss n
  have hz := tri_zero_from_gauss
  rw [hz] at ht
  omega

end Tawatur.NicomachusTelescope
