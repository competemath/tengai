import Tengai.Robotics.ControlBarrier
import Tengai.Bounds.ConvexOptimization

namespace Tawatur.DCBFViaClampContraction

open Tengai.Bounds
open Tengai.Robotics

def negDeficit (h : Nat → Int) (k : Nat) : Int :=
  if h k < 0 then -h k else 0

theorem deficit_zero_at_start {s a : Int} {h : Nat → Int} (hc : DiscreteCBF s a h) :
    negDeficit h 0 = 0 := by
  dsimp [negDeficit]
  have hi := dcbf_init_safe hc
  split <;> omega

theorem deficit_contraction {s a : Int} {h : Nat → Int} (hc : DiscreteCBF s a h) :
    ContractionTrajectory s (s - a) (negDeficit h) := by
  have hr := dcbf_to_retention hc
  refine contraction_intro hr.pos_scale hr.nonneg_retain ?_
  intro k
  dsimp [negDeficit]
  have hstep := hr.step_ge k
  have hs := hr.pos_scale
  have hret := hr.nonneg_retain
  split
  · split
    · have he1 : s * (-h (k + 1)) = -(s * h (k + 1)) := by grind
      have he2 : (s - a) * (-h k) = -((s - a) * h k) := by grind
      omega
    · have hn : 0 < -h (k + 1) := by omega
      have hp := Int.mul_pos hs hn
      have hp2 := Int.mul_nonneg hret (by omega : 0 ≤ h k)
      have he : s * (-h (k + 1)) = -(s * h (k + 1)) := by grind
      omega
  · split
    · have hp : 0 ≤ (s - a) * (-h k) := Int.mul_nonneg hret (by omega)
      omega
    · omega

theorem dcbf_forward_invariance {s a : Int} {h : Nat → Int}
    (hc : DiscreteCBF s a h) (n : Nat) : 0 ≤ h n := by
  have hd := discrete_contraction_decay (deficit_contraction hc) n
  rw [deficit_zero_at_start hc] at hd
  have hz : powInt (s - a) n * 0 = 0 := by omega
  rw [hz] at hd
  have hps := pow_int_pos (dcbf_to_retention hc).pos_scale n
  dsimp [negDeficit] at hd
  split at hd
  · have hp := Int.mul_pos hps (by omega : 0 < -h n)
    omega
  · omega

end Tawatur.DCBFViaClampContraction
