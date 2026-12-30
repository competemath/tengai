import Tengai.Robotics.SurgicalRCM

namespace Tawatur.WristManipPureQuat

open Tengai.Algebra
open Tengai.Geometry
open Tengai.Robotics

theorem pure_quat_norm_vec (v : Vec3) : normSqQ (vecToQuat v) = normSq3 v := by
  rw [vec_to_quat_def, norm_sq_q_def, norm_sq3_def]
  grind

theorem wrist_via_quat_norm (a1 a2 : Vec3) :
    wristManipGram a1 a2 = normSqQ (mulQ (vecToQuat a1) (vecToQuat a2)) - dot3 a1 a2 * dot3 a1 a2 := by
  rw [wrist_manip_gram_def, norm_sq_mul_q, pure_quat_norm_vec, pure_quat_norm_vec]

theorem quat_prod_sub_dot_sq (a1 a2 : Vec3) :
    normSqQ (mulQ (vecToQuat a1) (vecToQuat a2)) - dot3 a1 a2 * dot3 a1 a2 =
      normSq3 (cross3 a1 a2) := by
  rw [pure_quat_mul_eq_dot_cross, norm_sq_q_def, norm_sq3_def]
  grind

theorem wrist_manipulability_eq_cross_sq (axis1 axis2 : Vec3) :
    wristManipGram axis1 axis2 = normSq3 (cross3 axis1 axis2) := by
  rw [wrist_via_quat_norm, quat_prod_sub_dot_sq]

end Tawatur.WristManipPureQuat
