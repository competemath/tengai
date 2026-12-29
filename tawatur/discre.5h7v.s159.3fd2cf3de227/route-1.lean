import Tengai.Robotics.KinematicsPassivity
import Tengai.Bounds.ConvexOptimization

namespace Tawatur.PassiveFeedbackViaParallel

open Tengai.Bounds
open Tengai.Robotics

theorem single_closed_port_lyapunov {st su di : Nat → Int} {minDiss : Int}
    (hp : PassivePort st su di)
    (hmd : 0 ≤ minDiss)
    (hsu_nonpos : ∀ k : Nat, su k ≤ 0)
    (hdi_ge : ∀ k : Nat, minDiss ≤ di k) :
    DiscreteLyapunov minDiss st := by
  refine lyapunov_intro hmd hp.nonneg_storage ?_
  intro k
  have hb := hp.step_balance k
  have hs := hsu_nonpos k
  have hd := hdi_ge k
  have hbox := clamp_in_box (lo := su k) (hi := 0) hs (su k)
  have hid := clamp_id_of_in_box (lo := su k) (hi := 0) (by omega) hs
  have hbn := bregman_sq_nonneg (clampInt (su k) 0 (su k)) 0
  rw [hid, bregman_sq_def] at hbn
  omega

theorem passive_feedback_lyapunov {st1 su1 di1 st2 su2 di2 : Nat → Int} {minDiss : Int}
    (h1 : PassivePort st1 su1 di1) (h2 : PassivePort st2 su2 di2)
    (hmd : 0 ≤ minDiss)
    (hskew : ∀ k : Nat, su1 k + su2 k ≤ 0)
    (hdamp : ∀ k : Nat, minDiss ≤ di1 k + di2 k) :
    DiscreteLyapunov minDiss (fun k => st1 k + st2 k) :=
  single_closed_port_lyapunov (passive_port_parallel h1 h2) hmd hskew hdamp

end Tawatur.PassiveFeedbackViaParallel
