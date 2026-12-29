import Tengai.Robotics.ControlBarrier

namespace Tawatur.DCBFViaExpEnvelope

open Tengai.Bounds
open Tengai.Robotics

theorem nonneg_of_pos_mul_nonneg {p x : Int} (hp : 0 < p) (hm : 0 ≤ p * x) : 0 ≤ x := by
  if hx : 0 ≤ x then
    exact hx
  else
    have hn : 0 < -x := by omega
    have hprod := Int.mul_pos hp hn
    have he : p * (-x) = -(p * x) := by grind
    omega

theorem dcbf_lower_pow_nonneg {s a : Int} {h : Nat → Int}
    (hc : DiscreteCBF s a h) (n : Nat) :
    0 ≤ powInt (s - a) n * h 0 := by
  have hr : 0 ≤ s - a := by have := hc.alpha_le_scale; omega
  exact Int.mul_nonneg (pow_int_nonneg hr n) (dcbf_init_safe hc)

theorem dcbf_forward_invariance {s a : Int} {h : Nat → Int}
    (hc : DiscreteCBF s a h) (n : Nat) : 0 ≤ h n := by
  have henv := dcbf_exponential_envelope hc n
  have hlow := dcbf_lower_pow_nonneg hc n
  have hps := pow_int_pos hc.pos_scale n
  exact nonneg_of_pos_mul_nonneg hps (by omega)

end Tawatur.DCBFViaExpEnvelope
