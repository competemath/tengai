import Tengai.Robotics.SurgicalRCM

namespace Tawatur.RCMSafeViaOnTrocarAxis

open Tengai.Geometry
open Tengai.Robotics

theorem shaft_diff_base_to_tip (trocar dir : Vec3) (b t : Int) :
    subV3 (rcmShaftPoint trocar dir t) (rcmShaftPoint trocar dir b) = scaleV3 (t - b) dir := by
  rw [rcm_shaft_point_def, rcm_shaft_point_def, add_v3_def, add_v3_def,
      scale_v3_def, scale_v3_def, scale_v3_def, sub_v3_def]
  exact vec3_ext (by grind) (by grind) (by grind)

theorem shaft_diff_base_to_trocar (trocar dir : Vec3) (b : Int) :
    subV3 trocar (rcmShaftPoint trocar dir b) = scaleV3 (-b) dir := by
  rw [rcm_shaft_point_def, add_v3_def, scale_v3_def, scale_v3_def, sub_v3_def]
  exact vec3_ext (by grind) (by grind) (by grind)

theorem rcm_on_trocar_axis (trocar dir : Vec3) (lamBase lamTip : Int) :
    OnTrocarAxis (rcmShaftPoint trocar dir lamBase) (rcmShaftPoint trocar dir lamTip) trocar := by
  apply on_trocar_axis_intro
  apply collinear3_intro
  rw [shaft_diff_base_to_tip, shaft_diff_base_to_trocar,
      cross3_scale_left, cross3_scale_right, cross3_self,
      zero_v3_def, scale_v3_def, scale_v3_def]
  exact vec3_ext (by grind) (by grind) (by grind)

theorem rcm_pivoting_always_safe (trocar dir : Vec3) (lamBase lamTip radSq : Int) (hr : 0 ≤ radSq) :
    TrocarSafeClearance (rcmShaftPoint trocar dir lamBase) (rcmShaftPoint trocar dir lamTip) trocar radSq :=
  on_trocar_axis_implies_safe (rcm_on_trocar_axis trocar dir lamBase lamTip) hr

end Tawatur.RCMSafeViaOnTrocarAxis
