import Tengai.Robotics.KinematicsPassivity

namespace Tawatur.TeleopViaZeroAlphaDCBF

open Tengai.Robotics

def passivitySlack (st su di : Nat → Int) (k : Nat) : Int :=
  (st 0 + portSum su k) - (st k + portSum di k)

theorem passivity_slack_is_dcbf {st su di : Nat → Int}
    (hp : PassivePort st su di) :
    DiscreteCBF 1 0 (passivitySlack st su di) := by
  refine dcbf_intro (by omega) (by omega) (by omega) ?_ ?_
  · dsimp [passivitySlack]
    rw [port_sum_zero, port_sum_zero]
    omega
  · intro k
    dsimp [passivitySlack]
    rw [port_sum_succ, port_sum_succ]
    have hb := hp.step_balance k
    omega

theorem teleop_passivity_energy_bound {st su di : Nat → Int}
    (hp : PassivePort st su di) (n : Nat) :
    st n + portSum di n ≤ st 0 + portSum su n := by
  have henv := dcbf_exponential_envelope (passivity_slack_is_dcbf hp) n
  have hi := dcbf_init_safe (passivity_slack_is_dcbf hp)
  have h1 : Tengai.Bounds.powInt (1 - 0) n = 1 := Tengai.Bounds.one_pow_int n
  have h2 : Tengai.Bounds.powInt 1 n = 1 := Tengai.Bounds.one_pow_int n
  rw [h1, h2] at henv
  dsimp [passivitySlack] at henv hi
  omega

end Tawatur.TeleopViaZeroAlphaDCBF
