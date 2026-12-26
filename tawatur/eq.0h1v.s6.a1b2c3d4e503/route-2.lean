import Tengai.Combinatorics.Sums

/-!
# Alternate Route 2 for `Tengai.Combinatorics.sum_first_odds`: Telescoping Square Differences

Identifies `oddSum n` with `teleDiffSum (fun k => k * k) n` and applies `tele_diff_sum_eq`.
-/

namespace Tawatur.OddSumTelescope

open Tengai.Combinatorics

theorem sq_step_diff (k : Nat) : (k + 1) * (k + 1) - k * k = 2 * k + 1 := by
  have hexp : (k + 1) * (k + 1) = k * k + (2 * k + 1) := by grind
  omega

theorem sq_monotone (k : Nat) : k * k ≤ (k + 1) * (k + 1) :=
  Nat.mul_le_mul (by omega) (by omega)

theorem odd_sum_eq_tele_sq (n : Nat) : oddSum n = teleDiffSum (fun k => k * k) n := by
  induction n with
  | zero =>
    rw [odd_sum_zero, tele_diff_sum_zero]
  | succ k ih =>
    rw [odd_sum_succ, tele_diff_sum_succ, ih, sq_step_diff]

theorem sum_first_odds (n : Nat) : oddSum n = n * n := by
  rw [odd_sum_eq_tele_sq n]
  have ht := tele_diff_sum_eq (fun k => k * k) sq_monotone n
  omega

end Tawatur.OddSumTelescope
