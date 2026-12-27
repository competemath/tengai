import Tengai.Combinatorics.Sums

/-!
# Alternate Route 1 for `Tengai.Combinatorics.nicomachus_cube_sum`: Telescoping Triangular Squares

Identifies `cubeSum n` with `teleDiffSum (fun k => triSum k * triSum k) n` and collapses via `tele_diff_sum_eq`.
-/

namespace Tawatur.NicomachusTelescope

open Tengai.Combinatorics

theorem tri_sq_mono (k : Nat) : triSum k * triSum k ≤ triSum (k + 1) * triSum (k + 1) := by
  have h := tri_sq_diff_eq_cube k
  omega

theorem tri_sq_step_sub (k : Nat) :
    triSum (k + 1) * triSum (k + 1) - triSum k * triSum k = (k + 1) * (k + 1) * (k + 1) := by
  have h := tri_sq_diff_eq_cube k
  omega

theorem cube_sum_eq_tele_tri_sq (n : Nat) :
    cubeSum n = teleDiffSum (fun k => triSum k * triSum k) n := by
  induction n with
  | zero =>
    rw [cube_sum_zero, tele_diff_sum_zero]
  | succ k ih =>
    rw [cube_sum_succ, tele_diff_sum_succ, ih, tri_sq_step_sub]

theorem nicomachus_cube_sum (n : Nat) : cubeSum n = triSum n * triSum n := by
  rw [cube_sum_eq_tele_tri_sq n]
  have ht := tele_diff_sum_eq (fun k => triSum k * triSum k) tri_sq_mono n
  have h0 : triSum 0 * triSum 0 = 0 := by rw [tri_sum_zero]
  omega

end Tawatur.NicomachusTelescope
