import Tengai.Robotics.SurgicalRCM

namespace Tawatur.RCMSafeViaHat3Monotone

open Tengai.Geometry
open Tengai.Robotics

theorem hat3_trocar_cross_zero (trocar dir : Vec3) (lamBase lamTip : Int) :
    matVec3 (hat3 (subV3 (rcmShaftPoint trocar dir lamTip) (rcmShaftPoint trocar dir lamBase)))
      (subV3 trocar (rcmShaftPoint trocar dir lamBase)) = zeroV3 := by
  rw [rcm_shaft_point_def, rcm_shaft_point_def, add_v3_def, add_v3_def,
      scale_v3_def, scale_v3_def, sub_v3_def, sub_v3_def, hat3_def, mat_vec3_def, zero_v3_def]
  exact vec3_ext (by grind) (by grind) (by grind)

theorem zero_radius_trocar_safe (trocar dir : Vec3) (lamBase lamTip : Int) :
    TrocarSafeClearance (rcmShaftPoint trocar dir lamBase) (rcmShaftPoint trocar dir lamTip) trocar 0 := by
  refine trocar_safe_intro (by omega) ?_
  rw [trocar_cross_area_sq_def, ← hat3_vec_eq_cross, hat3_trocar_cross_zero,
      zero_v3_def, norm_sq3_def]
  dsimp only
  omega

theorem rcm_pivoting_always_safe (trocar dir : Vec3) (lamBase lamTip radSq : Int) (hr : 0 ≤ radSq) :
    TrocarSafeClearance (rcmShaftPoint trocar dir lamBase) (rcmShaftPoint trocar dir lamTip) trocar radSq :=
  trocar_safe_monotone_rad (zero_radius_trocar_safe trocar dir lamBase lamTip) hr

end Tawatur.RCMSafeViaHat3Monotone
