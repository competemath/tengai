import Tengai.Combinatorics.Binomial

namespace Tawatur.FaulhaberCubeTelescope

open Tengai.Combinatorics

theorem cube_mono_step (k : Nat) : k * k * k ≤ (k + 1) * (k + 1) * (k + 1) := by
  have hexp : (k + 1) * (k + 1) * (k + 1) = k * k * k + 3 * (k * k) + 3 * k + 1 := by grind
  omega

theorem cube_forward_diff (k : Nat) :
    (k + 1) * (k + 1) * (k + 1) - k * k * k = 3 * (k * k) + 3 * k + 1 := by
  have hexp : (k + 1) * (k + 1) * (k + 1) = k * k * k + (3 * (k * k) + 3 * k + 1) := by grind
  omega

theorem tele_cubes_decomp (n : Nat) :
    teleDiffSum (fun k => k * k * k) (n + 1) =
      3 * sqSum n + 3 * triSum n + (n + 1) := by
  induction n with
  | zero =>
    rw [tele_diff_sum_succ, tele_diff_sum_zero, cube_forward_diff, sq_sum_zero, tri_sum_zero]
  | succ k ih =>
    rw [tele_diff_sum_succ (fun j => j * j * j) (k + 1), ih, cube_forward_diff (k + 1),
        sq_sum_succ, tri_sum_succ]
    grind

theorem faulhaber_sq_sum (n : Nat) : 6 * sqSum n = n * (n + 1) * (2 * n + 1) := by
  have ht := tele_diff_sum_eq (fun k => k * k * k) cube_mono_step (n + 1)
  have hd := tele_cubes_decomp n
  have hg := gauss_tri_sum n
  have h2 : 2 * (3 * sqSum n + 3 * triSum n + (n + 1)) =
      6 * sqSum n + 3 * (2 * triSum n) + 2 * (n + 1) := by grind
  have hc : (n + 1) * (n + 1) * (n + 1) = n * (n + 1) * (n + 2) + (n + 1) := by grind
  rw [hd] at ht
  have heq : 2 * (3 * sqSum n + 3 * triSum n + (n + 1)) = 2 * ((n + 1) * (n + 1) * (n + 1)) := by omega
  rw [h2, hg] at heq
  grind

end Tawatur.FaulhaberCubeTelescope
