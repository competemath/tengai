import Tengai.Bounds.KalmanMPC
import Tengai.Robotics.KinematicsPassivity

namespace Tawatur.MPCPassivePort

open Tengai.Bounds
open Tengai.Robotics

private theorem port_sum_eq_mpc (stage : Nat → Int) (n : Nat) :
    portSum stage n = mpcStageSum stage n := by
  induction n with
  | zero =>
    rw [port_sum_zero, mpc_stage_sum_zero]
  | succ k ih =>
    rw [port_sum_succ, mpc_stage_sum_succ, ih]

private theorem port_sum_const_zero (n : Nat) :
    portSum (fun _ => (0 : Int)) n = 0 := by
  induction n with
  | zero =>
    rw [port_sum_zero]
  | succ k ih =>
    rw [port_sum_succ, ih]
    omega

theorem mpc_cumulative_cost_bound {val stage : Nat → Int}
    (hcert : MPCLyapunovCert val stage) (n : Nat) :
    val n + mpcStageSum stage n ≤ val 0 := by
  have hp : PassivePort val (fun _ => 0) stage :=
    passive_port_intro
      (mpc_cert_val_nonneg hcert)
      (mpc_cert_stage_nonneg hcert)
      (fun k => by
        have hd := mpc_cert_descent hcert k
        omega)
  have htele := teleop_passivity_energy_bound hp n
  rw [port_sum_eq_mpc stage n, port_sum_const_zero n] at htele
  omega

end Tawatur.MPCPassivePort
