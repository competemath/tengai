import Tengai.Robotics.ControlBarrier

/-!
# Tengai.Negative.ControlSharpness

Control-theoretic counterexamples & sharpness witnesses (`DiscreteCBF`, `Hurwitz3`, passivity)
shared by `ControlOptimization` and `SurgicalRobotics` modes without loading `SurgicalRCM`,
`DexterousTooling`, or `Physics`.
-/

namespace Tengai.Negative

open Tengai.Robotics

/-- Discrete Control Barrier Function Overshoot Counterexample:
    if attenuation rate `alpha = 2` exceeds `scale = 1` (`alpha > scale`, violating `alpha ≤ scale`),
    the barrier law `(scale - alpha) * h(k) ≤ scale * h(k+1)` allows `h(0) = 1 ≥ 0` to jump to `h(1) = -1 < 0`! -/
theorem cx_dcbf_alpha_gt_scale_exits_safe_set :
    (0 : Int) < 1 ∧ (0 : Int) ≤ 1 ∧ ((1 : Int) - 2) * 1 ≤ 1 * (-1) ∧ ¬ ((0 : Int) ≤ -1) :=
  ⟨by omega, by omega, by omega, by omega⟩

/-- Routh-Hurwitz 3rd-Order Positivity Trap Counterexample:
    polynomial `s^3 + s^2 + s + 2` has ALL FOUR coefficients strictly positive (`1, 1, 1, 2 > 0`),
    yet FAILS `Hurwitz3 1 1 1 2` because `a1 * a2 = 1 ≤ 2 = a0 * a3` (unstable right-half-plane poles!). -/
theorem cx_hurwitz3_positive_coeffs_unstable :
    (0 : Int) < 1 ∧ (0 : Int) < 2 ∧ ¬ Hurwitz3 1 1 1 2 := by
  refine ⟨by omega, by omega, ?_⟩
  intro hh
  have hm := hurwitz3_routh_margin hh
  omega

/-- Teleoperation Active-Delay Passivity Violation: negative damping (`diss = -2 < 0`) allows stored
    energy to jump to `3 > 1 = storage(0) + supply(0)` with zero external input! -/
theorem cx_negative_damping_breaks_passivity :
    (3 : Int) + (-2) ≤ 1 + 0 ∧ ¬ ((3 : Int) ≤ 1 + 0) :=
  ⟨by omega, by omega⟩

end Tengai.Negative
