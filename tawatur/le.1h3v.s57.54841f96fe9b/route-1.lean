import Tengai.Bounds.KalmanMPC
import Tengai.Bounds.DiscreteGronwall

namespace Tawatur.MPCContraction

open Tengai.Bounds

theorem mpc_cumulative_cost_bound {val stage : Nat → Int}
    (hcert : MPCLyapunovCert val stage) (n : Nat) :
    val n + mpcStageSum stage n ≤ val 0 := by
  let E : Nat → Int := fun k => val k + mpcStageSum stage k
  have hE_step : ∀ k : Nat, 1 * E (k + 1) ≤ 1 * E k := fun k => by
    dsimp only [E]
    rw [mpc_stage_sum_succ]
    have hd := mpc_cert_descent hcert k
    omega
  have hcon : ContractionTrajectory 1 1 E :=
    contraction_intro (by omega) (by omega) hE_step
  have hdec := discrete_contraction_decay hcon n
  rw [one_pow_int n] at hdec
  dsimp only [E] at hdec
  rw [mpc_stage_sum_zero] at hdec
  omega

end Tawatur.MPCContraction
