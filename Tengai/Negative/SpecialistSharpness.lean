import Tengai.Negative.Sharpness
import Tengai.Combinatorics.Graphs
import Tengai.Algebra.Quaternions
import Tengai.Algebra.Matrices2
import Tengai.Bounds.DiscreteGronwall
import Tengai.Bounds.ConvexOptimization
import Tengai.Geometry.RigidSE3
import Tengai.Robotics.KinematicsPassivity
import Tengai.Physics.Relativity
import Tengai.Physics.ElectromagnetismWaves

/-!
# Tengai.Negative.SpecialistSharpness

Domain-specific verified counterexamples and sharpness witnesses across Algebra, Combinatorics, Bounds,
3D Geometry (`SO(3)` / `SE(3)`), Minimally Invasive Surgical Robotics (Trocar RCM, Gimbal Lock, CBF Overshoot,
Routh-Hurwitz False Positivity, Teleoperation Active Instability), and Classical/Symplectic/Relativistic Physics
(Explicit Euler Energy Drift, Non-Central Torque, Spacelike Non-Causality).

Every theorem here is indexed automatically by `#tengai_disprove`, `by tengai` (post-failure), and `#tengai_search`.
-/

namespace Tengai.Negative

open Tengai.Arithmetic
open Tengai.Combinatorics
open Tengai.Algebra
open Tengai.Bounds
open Tengai.Geometry
open Tengai.Robotics
open Tengai.Physics

/-- Quaternions are non-commutative: `i * j = k ≠ -k = j * i`. -/
theorem cx_quat_mul_noncommutative : mulQ unitIQ unitJQ ≠ mulQ unitJQ unitIQ := by
  intro heq
  rw [mul_q_def, mul_q_def, unit_iq_def, unit_jq_def] at heq
  have hz := congrArg Quat.z heq
  dsimp only at hz
  omega

/-- `2x2` integer matrix multiplication is non-commutative. -/
theorem cx_mat2_mul_noncommutative :
    mulM2 ⟨1, 1, 0, 1⟩ ⟨1, 0, 1, 1⟩ ≠ mulM2 ⟨1, 0, 1, 1⟩ ⟨1, 1, 0, 1⟩ := by
  intro heq
  rw [mul_m2_def, mul_m2_def] at heq
  have ha := congrArg Mat2.a heq
  dsimp only at ha
  omega

/-- `n = 3` is a sum of four squares (`1^2 + 1^2 + 1^2 + 0^2`), yet NOT a sum of two squares (`3 ≡ 3 mod 4`). -/
theorem cx_sum_four_sq_not_sum_two_sq_three : SumFourSq 3 ∧ ¬ SumTwoSq 3 := by
  refine ⟨sum_two_sq_add_to_four (sum_two_sq_intro 1 1) (sum_two_sq_intro 1 0), ?_⟩
  intro hs2
  exact sum_two_sq_not_mod_four_three hs2 (mod_eq_refl 4 3)

/-- `n = 7` is a sum of four squares (`2^2 + 1^2 + 1^2 + 1^2`), yet obstructed from three squares by mod 8. -/
theorem cx_seven_four_sq_not_three_sq :
    SumFourSq 7 ∧ ∀ a b c : Nat, a * a + b * b + c * c ≠ 7 := by
  refine ⟨sum_two_sq_add_to_four (sum_two_sq_intro 2 1) (sum_two_sq_intro 1 1), ?_⟩
  intro a b c heq
  have hmod := not_three_sq_mod_eight_seven a b c
  rw [heq] at hmod
  exact hmod rfl

/-- `a^2 ≡ 1 (mod 8)` holds for odd `a`, NOT mod 16 (`3^2 = 9 ≢ 1 mod 16`). -/
theorem cx_odd_sq_not_mod_sixteen_one : Odd 3 ∧ ¬ ModEq 16 (3 * 3) 1 := by
  refine ⟨odd_of_mod_two rfl, ?_⟩
  intro hm
  have e := mod_eq_val hm
  omega

/-- Converse of Fermat's Little Theorem mod 3 fails on composites: `4^3 ≡ 4 (mod 3)` even though `¬ IsPrime 4`. -/
theorem cx_fermat_cube_converse_composite_four : ModEq 3 (4 * 4 * 4) 4 ∧ ¬ IsPrime 4 :=
  ⟨fermat_cube_mod_three 4, not_is_prime_four⟩

/-- Rearrangement inequality fails if sequences are anti-sorted (`1 ≤ 2`, `2 > 1`). -/
theorem cx_rearrangement_antisorted_fails :
    (1 : Int) ≤ 2 ∧ ¬ ((1 : Int) * 1 + 2 * 2 ≤ 1 * 2 + 2 * 1) :=
  ⟨by omega, by omega⟩

/-- Bernoulli's inequality `1 + n x ≤ (1 + x)^n` fails below `-1` (`x = -4, n = 3`: `-11 > -27`). -/
theorem cx_bernoulli_below_minus_one_fails :
    ¬ ((1 : Int) + (3 : Int) * (-4) ≤ powInt (1 + (-4)) 3) := by
  rw [pow_int_succ, pow_int_succ, pow_int_succ, pow_int_zero]
  omega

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

/-- Surgical Robotics Trocar RCM Violation Counterexample:
    translating a vertical surgical shaft laterally by `2` mm (`base = (2,0,-5)`, `tip = (2,0,5)`)
    while the abdominal trocar sits at `(0,0,0)` violates `1` mm radial trocar tolerance (`maxRadSq = 1`),
    even though both endpoints lie inside a standard `[-10, 10]³` workspace bounding box! -/
theorem cx_surgical_lateral_shift_violates_trocar_rcm :
    normSq3 ⟨2, 0, -5⟩ ≤ 100 ∧ normSq3 ⟨2, 0, 5⟩ ≤ 100 ∧
      ¬ TrocarSafeClearance ⟨2, 0, -5⟩ ⟨2, 0, 5⟩ zeroV3 1 := by
  refine ⟨by rw [norm_sq3_def]; decide, by rw [norm_sq3_def]; decide, ?_⟩
  intro hsafe
  have ha := trocar_safe_area_le hsafe
  rw [trocar_cross_area_sq_def, zero_v3_def, sub_v3_def, sub_v3_def,
      cross3_def, norm_sq3_def, norm_sq3_def] at ha
  dsimp only at ha
  omega

/-- Surgical Wrist Gimbal-Lock Counterexample: two unit-norm joint axes `(e3V3, e3V3)` both have
    `normSq3 = 1 > 0`, yet when aligned (`pitch = 0` singularity) their Yoshikawa manipulability vanishes! -/
theorem cx_surgical_wrist_gimbal_lock :
    normSq3 e3V3 = 1 ∧ GimbalLocked e3V3 e3V3 ∧ ¬ (0 < wristManipGram e3V3 e3V3) := by
  refine ⟨by rw [e3_v3_def, norm_sq3_def]; rfl, gimbal_locked_self e3V3, ?_⟩
  rw [gimbal_locked_spec (gimbal_locked_self e3V3)]
  omega

/-- Separating-Plane Sharpness Counterexample: endpoints `(-3, 1, 0)` and `(3, 1, 0)` BOTH lie outside
    an artery sphere of radius `R = 2` (`distSq = 10 ≥ 4`), yet the straight segment midpoint `(0, 1, 0)`
    penetrates INSIDE the artery (`distSq = 1 < 4`) because the exterior of a sphere is non-convex! -/
theorem cx_endpoint_keepout_penetrates_artery_midpoint :
    AnatomicalKeepOut zeroV3 4 ⟨-3, 1, 0⟩ ∧
      AnatomicalKeepOut zeroV3 4 ⟨3, 1, 0⟩ ∧
      ¬ AnatomicalKeepOut zeroV3 4 ⟨0, 1, 0⟩ := by
  refine ⟨keep_out_intro (by omega) (by rw [dist_sq3_def, zero_v3_def, sub_v3_def, norm_sq3_def]; decide),
          keep_out_intro (by omega) (by rw [dist_sq3_def, zero_v3_def, sub_v3_def, norm_sq3_def]; decide), ?_⟩
  intro hmid
  have hd := keep_out_dist hmid
  rw [dist_sq3_def, zero_v3_def, sub_v3_def, norm_sq3_def] at hd
  dsimp only at hd
  omega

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

/-- Explicit Euler Energy Conservation Failure Counterexample:
    for an undamped harmonic oscillator (`ω^2 = 1`, step `h = 1`, initial state `q = 1, p = 0`),
    true energy starts at `1`, yet Explicit Euler jumps to energy `2 ≠ 1` in ONE step! -/
theorem cx_explicit_euler_gains_energy :
    harmEnergy 1 ⟨1, 0⟩ = 1 ∧
      harmEnergy 1 (eulerStep 1 1 ⟨1, 0⟩) = 2 ∧
      harmEnergy 1 (eulerStep 1 1 ⟨1, 0⟩) ≠ harmEnergy 1 ⟨1, 0⟩ := by
  have h0 : harmEnergy 1 ⟨1, 0⟩ = 1 := by rw [harm_energy_def]; rfl
  have h1 : harmEnergy 1 (eulerStep 1 1 ⟨1, 0⟩) = 2 := by
    rw [euler_harm_energy_growth, h0]; rfl
  exact ⟨h0, h1, by rw [h0, h1]; omega⟩

/-- Symplectic Leapfrog Super-CFL Instability Counterexample:
    when `h^2 * ω^2 = 9 > 4` (`h = 3, ω^2 = 1`), the shadow Hamiltonian at `(q = 2, p = -3)` becomes negative! -/
theorem cx_verlet_above_cfl_indefinite :
    verletShadowEnergy 3 1 ⟨2, -3⟩ < 0 ∧ ¬ (0 ≤ 4 * verletShadowEnergy 3 1 ⟨2, -3⟩) := by
  rw [verlet_shadow_energy_def]
  decide

/-- Non-Central Force Breaks Orbital Angular Momentum Conservation:
    transverse force `F = e2V3` at position `r = e1V3` produces nonzero torque `torque3 e1V3 e2V3 = e3V3 ≠ 0`. -/
theorem cx_noncentral_force_nonzero_torque :
    torque3 e1V3 e2V3 ≠ zeroV3 := by
  intro hz
  rw [torque3_def, cross3_basis_e1_e2, e3_v3_def, zero_v3_def] at hz
  have h3 := congrArg Vec3.z hz
  dsimp only at h3
  omega

/-- Minkowski Spacelike Separation Counterexample: `(ct = 1, x = 2, 0, 0)` has `0 < ct`,
    yet is `Spacelike` (`minkowskiSq = -3 < 0`), NOT `Timelike`! -/
theorem cx_spacelike_not_timelike :
    (0 : Int) < 1 ∧ Spacelike ⟨1, 2, 0, 0⟩ ∧ ¬ Timelike ⟨1, 2, 0, 0⟩ := by
  refine ⟨by omega, spacelike_intro (by rw [minkowski_sq_def]; decide), ?_⟩
  intro ht
  have hp := timelike_spec ht
  rw [minkowski_sq_def] at hp
  dsimp only at hp
  omega

/-- Superluminal Boost Invalidity Counterexample: `(g = 1, bg = 2)` (`v = 2c > c`) admits NO valid
    `ScaledLorentzParams 1 2 s` for any `s : Int`! -/
theorem cx_superluminal_boost_impossible (s : Int) :
    ¬ ScaledLorentzParams 1 2 s := by
  intro hl
  have hb := lorentz_subluminal_bound hl
  omega

/-- Minkowski Null-Ray Non-Linearity Counterexample: two nonzero null vectors `(1, 1, 0, 0)` and
    `(1, -1, 0, 0)` sum to a strictly `Timelike` vector `(2, 0, 0, 0)`! -/
theorem cx_two_null_rays_sum_to_timelike :
    Nullcone ⟨1, 1, 0, 0⟩ ∧ Nullcone ⟨1, -1, 0, 0⟩ ∧
      Timelike (addE4 ⟨1, 1, 0, 0⟩ ⟨1, -1, 0, 0⟩) ∧
      ¬ Nullcone (addE4 ⟨1, 1, 0, 0⟩ ⟨1, -1, 0, 0⟩) := by
  refine ⟨nullcone_intro (by rw [minkowski_sq_def]; rfl),
          nullcone_intro (by rw [minkowski_sq_def]; rfl),
          timelike_intro (by rw [add_e4_def, minkowski_sq_def]; decide), ?_⟩
  intro hn
  have hz := nullcone_spec hn
  rw [add_e4_def, minkowski_sq_def] at hz
  dsimp only at hz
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

/-- Pure Electrostatic Near-Field Zero-Poynting Counterexample:
    `F = ⟨e1V3, zeroV3⟩` has positive energy `emTwiceEnergy F = 1 > 0`, yet `poyntingVec F = zeroV3`
    (does NOT saturate the plane-wave identity `4 ‖S‖^2 = (2u)^2`)! -/
theorem cx_electrostatic_zero_poynting :
    0 < emTwiceEnergy ⟨e1V3, zeroV3⟩ ∧
      4 * normSq3 (poyntingVec ⟨e1V3, zeroV3⟩) <
        emTwiceEnergy ⟨e1V3, zeroV3⟩ * emTwiceEnergy ⟨e1V3, zeroV3⟩ := by
  rw [em_twice_energy_def, poynting_vec_def, e1_v3_def, zero_v3_def,
      cross3_def, norm_sq3_def, norm_sq3_def, norm_sq3_def]
  decide

end Tengai.Negative
