import Tengai.Bounds.ConvexOptimization
import Tengai.Bounds.KalmanMPC
import Tengai.Geometry.RigidSE3

/-!
# Tengai.Negative.GeometryConvexSharpness

Counterexamples and sharpness witnesses for 3D Geometry (`Vec3`, `SO(3)`), Convex Optimization
(`clampInt`, `twiceHuber`, `gdQuadStep`), and Kalman/MPC estimation (`naiveKalmanCov1D`, `fenchelQuadGap`).
Shared by `SurgicalRobotics`, `Physics`, and `ControlOptimization` modes with zero Robotics/Physics coupling.
-/

namespace Tengai.Negative

open Tengai.Bounds
open Tengai.Geometry

/-- 3D vector cross product is NOT associative: `e1 × (e1 × e2) = -e2 ≠ 0 = (e1 × e1) × e2`. -/
theorem cx_cross3_not_associative :
    cross3 e1V3 (cross3 e1V3 e2V3) ≠ cross3 (cross3 e1V3 e1V3) e2V3 := by
  intro heq
  rw [e1_v3_def, e2_v3_def, cross3_def, cross3_def, cross3_def, cross3_def] at heq
  have hy := congrArg Vec3.y heq
  dsimp only at hy
  omega

/-- 3D `SO(3)` rotations do NOT commute: 90° about X then 90° about Y ≠ 90° about Y then 90° about X! -/
theorem cx_so3_rotations_noncommutative :
    ScaledSO3 rotX90M3 1 ∧ ScaledSO3 rotY90M3 1 ∧
      mulM3 rotX90M3 rotY90M3 ≠ mulM3 rotY90M3 rotX90M3 := by
  refine ⟨scaled_so3_rotx90, scaled_so3_roty90, ?_⟩
  intro heq
  rw [rotx90_m3_def, roty90_m3_def, mul_m3_def, mul_m3_def] at heq
  have hr1 := congrArg (fun M : Mat3 => M.r1.y) heq
  dsimp only at hr1
  omega

/-- Gradient-Descent Step-Size Overshoot Counterexample:
    when `lr = 3 > 2 * s = 2` (`s = 1, target = 0, x = 1`), `gdQuadStep 1 3 0 1 = -2` strictly INCREASES
    squared error (`bregmanSq (-2) 0 = 4 > 1 = s^2 * bregmanSq 1 0`)! -/
theorem cx_gd_overstep_diverges :
    (0 : Int) < 3 ∧
      (1 : Int) * 1 * bregmanSq 1 0 < bregmanSq (gdQuadStep 1 3 0 1) (1 * 0) := by
  rw [gd_quad_step_def, bregman_sq_def, bregman_sq_def]
  decide

/-- Actuator Saturation Non-Linearity Counterexample:
    `clampInt (-1) 1 (1 + 1) = 1 ≠ 2 = clampInt (-1) 1 1 + clampInt (-1) 1 1`! -/
theorem cx_clamp_not_additive :
    clampInt (-1) 1 (1 + 1) ≠ clampInt (-1) 1 1 + clampInt (-1) 1 1 := by
  rw [clamp_int_def, clamp_int_def]
  decide

/-- Huber Robust Loss Outlier Sub-Quadraticity Witness:
    for threshold `δ = 1` and outlier `x = 10`, `twiceHuber 1 10 = 19 < 100 = 10 * 10`! -/
theorem cx_huber_outlier_strictly_below_l2 :
    twiceHuber 1 10 = 19 ∧ twiceHuber 1 10 < 10 * 10 := by
  rw [twice_huber_def, bregman_sq_def, clamp_int_def]
  decide

/-- Naive Non-Joseph Kalman Update Negative-Variance Failure Counterexample:
    for `scale = 1, gain = 2, h = 1, p = 1, r = 1`, naive `(1 - k h) p = -1 < 0` becomes unphysical,
    whereas Joseph stabilized form `josephCov1D 1 2 1 1 1 = 5 ≥ 0` stays positive! -/
theorem cx_naive_kalman_cov_goes_negative :
    naiveKalmanCov1D 1 2 1 1 < 0 ∧
      ¬ (0 ≤ naiveKalmanCov1D 1 2 1 1) ∧
      0 ≤ josephCov1D 1 2 1 1 1 := by
  rw [naive_kalman_cov1d_def, joseph_cov1d_def]
  decide

/-- Indefinite Bilinear Fenchel Form Counterexample:
    when `c^2 = 4 > 1 = a * b` (`a = 1, b = 1, c = 2`), `fenchelQuadGap 1 1 2 1 1 = -2 < 0`! -/
theorem cx_indefinite_fenchel_gap_negative :
    fenchelQuadGap 1 1 2 1 1 < 0 ∧ ¬ (0 ≤ fenchelQuadGap 1 1 2 1 1) := by
  rw [fenchel_quad_gap_def]
  decide

end Tengai.Negative
