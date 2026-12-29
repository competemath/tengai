import Tengai.Combinatorics.Binomial

namespace Tawatur.HockeyStickTelescope

open Tengai.Combinatorics

theorem pascal_diag_mono (r i : Nat) :
    choose (r + i + 1) (r + 1) ≤ choose (r + (i + 1) + 1) (r + 1) := by
  have hs : r + (i + 1) + 1 = (r + i + 1) + 1 := by omega
  rw [hs, choose_succ_succ (r + i + 1) r]
  omega

theorem pascal_diag_step_diff (r i : Nat) :
    choose (r + (i + 1) + 1) (r + 1) - choose (r + i + 1) (r + 1) = choose (r + i + 1) r := by
  have hs : r + (i + 1) + 1 = (r + i + 1) + 1 := by omega
  rw [hs, choose_succ_succ (r + i + 1) r]
  omega

theorem base_choose_self_one (m : Nat) : choose m m = 1 := by
  induction m with
  | zero => exact choose_zero_right 0
  | succ k ih =>
    rw [choose_succ_succ, ih, choose_gt_zero (by omega)]

theorem diag_eq_base_add_tele (r n : Nat) :
    diagChooseSum r n = choose (r + 1) (r + 1) + teleDiffSum (fun i => choose (r + i + 1) (r + 1)) n := by
  induction n with
  | zero =>
    rw [diag_choose_sum_zero, tele_diff_sum_zero, base_choose_self_one r, base_choose_self_one (r + 1)]
  | succ k ih =>
    rw [diag_choose_sum_succ, tele_diff_sum_succ, ih, pascal_diag_step_diff]
    omega

theorem hockey_stick_choose (r n : Nat) :
    diagChooseSum r n = choose (r + n + 1) (r + 1) := by
  rw [diag_eq_base_add_tele r n]
  have ht := tele_diff_sum_eq (fun i => choose (r + i + 1) (r + 1)) (pascal_diag_mono r) n
  have hpos : 0 < choose (r + n + 1) (r + 1) := choose_pos (by omega)
  have hb : choose (r + 0 + 1) (r + 1) = choose (r + 1) (r + 1) := by
    have hz : r + 0 + 1 = r + 1 := by omega
    rw [hz]
  have hle : choose (r + 1) (r + 1) ≤ choose (r + n + 1) (r + 1) := by
    rw [base_choose_self_one (r + 1)]
    omega
  omega

end Tawatur.HockeyStickTelescope
