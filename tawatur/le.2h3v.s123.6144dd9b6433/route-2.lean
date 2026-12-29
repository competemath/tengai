import Tengai.Bounds.DiscreteGronwall

namespace Tawatur.GronwallHomogRetentionDual

open Tengai.Bounds

def negTraj (u : Nat → Int) (k : Nat) : Int := -u k

theorem build_dual_retention {g : Int} {u : Nat → Int}
    (hg : 1 ≤ g) (hstep : ∀ k : Nat, u (k + 1) ≤ g * u k) :
    RetentionTrajectory 1 g (negTraj u) := by
  refine retention_intro (by omega) (by omega) ?_
  intro k
  dsimp [negTraj]
  have hs := hstep k
  have he1 : g * (-u k) = -(g * u k) := by grind
  omega

theorem one_pow_via_pos (n : Nat) : powInt 1 n = 1 := by
  induction n with
  | zero => exact pow_int_zero 1
  | succ k ih =>
    have hp := pow_int_pos (b := 1) (by omega) (k + 1)
    have hm := pow_int_mono (a := 1) (b := 1) (by omega) (by omega) (k + 1)
    rw [pow_int_succ, ih]
    omega

theorem discrete_gronwall_homog {g : Int} {u : Nat → Int}
    (hg : 1 ≤ g) (hstep : ∀ k : Nat, u (k + 1) ≤ g * u k) (n : Nat) :
    u n ≤ powInt g n * u 0 := by
  have hr := discrete_retention_lower_bound (build_dual_retention hg hstep) n
  rw [one_pow_via_pos n] at hr
  dsimp [negTraj] at hr
  have he : powInt g n * (-u 0) = -(powInt g n * u 0) := by grind
  omega

end Tawatur.GronwallHomogRetentionDual
