import Tengai.Robotics.KinematicsPassivity

namespace Tawatur.LyapunovViaPassivePort

open Tengai.Robotics

theorem lyapunov_is_zero_supply_passive {c : Int} {v : Nat → Int}
    (hl : DiscreteLyapunov c v) :
    PassivePort v (fun _ => 0) (fun _ => c) := by
  refine passive_port_intro hl.nonneg_val (fun _ => hl.nonneg_drop) ?_
  intro k
  have hd := hl.step_descent k
  omega

theorem zero_port_sum (n : Nat) : portSum (fun _ => 0) n = 0 := by
  induction n with
  | zero => exact port_sum_zero _
  | succ k ih => rw [port_sum_succ, ih]; omega

theorem diss_const_sum (c : Int) (n : Nat) :
    portSum (fun _ => c) n = (n : Int) * c := by
  induction n with
  | zero => rw [port_sum_zero]; omega
  | succ k ih =>
    rw [port_sum_succ, ih]
    have hc : ((k + 1 : Nat) : Int) * c = (k : Int) * c + c := by grind
    omega

theorem lyapunov_finite_time_bound {c : Int} {v : Nat → Int}
    (hl : DiscreteLyapunov c v) (n : Nat) :
    (n : Int) * c ≤ v 0 := by
  have hex := passive_port_extraction_bounded (lyapunov_is_zero_supply_passive hl) n
  have heb := teleop_passivity_energy_bound (lyapunov_is_zero_supply_passive hl) n
  rw [zero_port_sum, diss_const_sum] at heb
  have hvn := hl.nonneg_val n
  omega

end Tawatur.LyapunovViaPassivePort
