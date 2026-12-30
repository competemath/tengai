import Tengai.Geometry.Vec3

namespace Tawatur.Parallelogram3PureQuat

open Tengai.Algebra
open Tengai.Geometry

theorem norm_vec_to_quat_eq (w : Vec3) : normSqQ (vecToQuat w) = normSq3 w := by
  rw [vec_to_quat_def, norm_sq_q_def, norm_sq3_def]
  grind

theorem vec_to_quat_add (u v : Vec3) :
    vecToQuat (addV3 u v) = addQ (vecToQuat u) (vecToQuat v) := by
  rw [add_v3_def, vec_to_quat_def, vec_to_quat_def, vec_to_quat_def, add_q_def]
  exact quat_ext (by grind) rfl rfl rfl

theorem vec_to_quat_sub (u v : Vec3) :
    vecToQuat (subV3 u v) = subQ (vecToQuat u) (vecToQuat v) := by
  rw [sub_v3_def, vec_to_quat_def, vec_to_quat_def, vec_to_quat_def, sub_q_def]
  exact quat_ext (by grind) rfl rfl rfl

theorem quat_parallelogram (p q : Quat) :
    normSqQ (addQ p q) + normSqQ (subQ p q) = 2 * (normSqQ p + normSqQ q) := by
  rw [add_q_def, sub_q_def, norm_sq_q_def, norm_sq_q_def, norm_sq_q_def, norm_sq_q_def]
  grind

theorem parallelogram_law_three (u v : Vec3) :
    normSq3 (addV3 u v) + normSq3 (subV3 u v) = 2 * (normSq3 u + normSq3 v) := by
  rw [← norm_vec_to_quat_eq (addV3 u v), ← norm_vec_to_quat_eq (subV3 u v),
      ← norm_vec_to_quat_eq u, ← norm_vec_to_quat_eq v,
      vec_to_quat_add, vec_to_quat_sub]
  exact quat_parallelogram (vecToQuat u) (vecToQuat v)

end Tawatur.Parallelogram3PureQuat
