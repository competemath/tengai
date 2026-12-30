import Tengai.Bounds.DiscreteGronwall

namespace Tawatur.GronwallHomogDirectInd

open Tengai.Bounds

theorem mul_monotone_left_pos {g a b : Int} (hg : 1 ≤ g) (hab : a ≤ b) :
    g * a ≤ g * b := by
  have hd : 0 ≤ g * (b - a) := Int.mul_nonneg (by omega) (by omega)
  have he : g * (b - a) = g * b - g * a := by grind
  omega

theorem discrete_gronwall_homog {g : Int} {u : Nat → Int}
    (hg : 1 ≤ g) (hstep : ∀ k : Nat, u (k + 1) ≤ g * u k) (n : Nat) :
    u n ≤ powInt g n * u 0 := by
  induction n with
  | zero =>
    rw [pow_int_zero]
    omega
  | succ k ih =>
    rw [pow_int_succ]
    have hs := hstep k
    have hm := mul_monotone_left_pos hg ih
    have hassoc : g * (powInt g k * u 0) = (g * powInt g k) * u 0 := by grind
    omega

end Tawatur.GronwallHomogDirectInd
