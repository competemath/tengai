import Tengai.Robotics.KinematicsPassivity

namespace Tawatur.TeleopViaPortTelescope

open Tengai.Robotics

theorem step_diff_add_diss_le {st su di : Nat → Int}
    (hp : PassivePort st su di) (k : Nat) :
    (st (k + 1) - st k) + di k ≤ su k := by
  have hb := hp.step_balance k
  omega

theorem teleop_passivity_energy_bound {st su di : Nat → Int}
    (hp : PassivePort st su di) (n : Nat) :
    st n + portSum di n ≤ st 0 + portSum su n := by
  have hm := port_sum_mono (step_diff_add_diss_le hp) n
  rw [port_sum_add] at hm
  have ht := port_sum_telescope st n
  omega

end Tawatur.TeleopViaPortTelescope
