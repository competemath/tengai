import Tengai.Robotics.KinematicsPassivity

namespace Tawatur.LyapunovViaPortTelescope

open Tengai.Robotics

theorem const_port_sum (c : Int) (n : Nat) :
    portSum (fun _ => c) n = (n : Int) * c := by
  induction n with
  | zero =>
    rw [port_sum_zero]
    omega
  | succ k ih =>
    rw [port_sum_succ, ih]
    have hc : ((k + 1 : Nat) : Int) * c = (k : Int) * c + c := by grind
    omega

theorem lyap_drop_port_le {c : Int} {v : Nat → Int}
    (hl : DiscreteLyapunov c v) (n : Nat) :
    portSum (fun _ => c) n ≤ portSum (fun k => v k - v (k + 1)) n := by
  apply port_sum_mono
  intro k
  have hs := hl.step_descent k
  omega

theorem neg_diff_telescope (v : Nat → Int) (n : Nat) :
    portSum (fun k => v k - v (k + 1)) n = v 0 - v n := by
  have ht := port_sum_telescope (fun k => -v k) n
  have heq : (fun k => -v (k + 1) - -v k) = (fun k => v k - v (k + 1)) := by
    funext k; omega
  rw [heq] at ht
  omega

theorem lyapunov_finite_time_bound {c : Int} {v : Nat → Int}
    (hl : DiscreteLyapunov c v) (n : Nat) :
    (n : Int) * c ≤ v 0 := by
  have h1 := lyap_drop_port_le hl n
  rw [const_port_sum, neg_diff_telescope] at h1
  have hvn := hl.nonneg_val n
  omega

end Tawatur.LyapunovViaPortTelescope
