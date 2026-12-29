import Tengai.Robotics.SurgicalRCM
import Tengai.Robotics.DexterousTooling

/-!
# Tengai.Negative.RoboticsSharpness

Surgical-robotics geometric & tendon counterexamples (`TrocarSafeClearance`, `GimbalLocked`,
`AnatomicalKeepOut`, `NoSlackTendonPair`, `skewSepProj`).
Imports ONLY `SurgicalRCM` and `DexterousTooling` — zero `Physics` modules loaded.
-/

namespace Tengai.Negative

open Tengai.Geometry
open Tengai.Robotics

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

/-- Unclamped Tendon Torque Slack Failure Counterexample:
    for pretension `t0 = 5`, minimum tension `tMin = 1`, and over-torque `u = 6 > 4 = t0 - tMin`,
    antagonist cable goes slack (`tendonMinus 5 6 = -1 < 1`) and violates `NoSlackTendonPair`! -/
theorem cx_tendon_overtorque_goes_slack :
    tendonMinus 5 6 < 0 ∧ ¬ NoSlackTendonPair 1 (tendonPlus 5 6) (tendonMinus 5 6) := by
  refine ⟨by rw [tendon_minus_def]; decide, ?_⟩
  intro hs
  have hm := no_slack_minus_ge hs
  rw [tendon_minus_def] at hm
  omega

/-- Parallel Surgical Shafts Skew-Normal Degeneracy Counterexample:
    two separated parallel shafts (`p1 = zeroV3`, `p2 = e1V3`, `d1 = e3V3`, `d2 = e3V3`) have
    `distSq3 p1 p2 = 1 > 0`, yet `skewSepProj p1 p2 e3V3 e3V3 = 0` because `d1 × d2 = 0`! -/
theorem cx_parallel_shafts_zero_skew_sep :
    distSq3 zeroV3 e1V3 = 1 ∧ skewSepProj zeroV3 e1V3 e3V3 e3V3 = 0 :=
  ⟨by rw [dist_sq3_def, zero_v3_def, e1_v3_def, sub_v3_def, norm_sq3_def]; rfl,
   skew_sep_proj_parallel_dirs zeroV3 e1V3 e3V3⟩

end Tengai.Negative
