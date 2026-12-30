import Tengai.Geometry.RigidSE3

namespace Tawatur.SE3DistViaAdjointDot

open Tengai.Geometry

theorem pose_sub_cancel_trans (T : Pose3) (p q : Vec3) :
    subV3 (applyPose3 T p) (applyPose3 T q) = matVec3 T.rot (subV3 p q) := by
  rw [apply_pose3_def, apply_pose3_def, add_v3_def, add_v3_def, sub_v3_def, sub_v3_def, mat_vec3_def,
      mat_vec3_def, mat_vec3_def]
  exact vec3_ext (by grind) (by grind) (by grind)

theorem scale_id_vec_act (c : Int) (d : Vec3) :
    matVec3 (scaleM3 c idM3) d = scaleV3 c d := by
  rw [scale_m3_def, id_m3_def, mat_vec3_def, scale_v3_def]
  exact vec3_ext (by grind) (by grind) (by grind)

theorem adjoint_rtr_norm {R : Mat3} {s : Int} (hR : ScaledSO3 R s) (d : Vec3) :
    normSq3 (matVec3 R d) = (s * s) * normSq3 d := by
  rw [← dot3_self_eq_norm_sq3 (matVec3 R d), dot3_mat_vec_adj, ← mat_vec3_mul,
      hR.orth_left, scale_id_vec_act, dot3_scale_right, dot3_self_eq_norm_sq3]

theorem se3_preserves_dist_sq {T : Pose3} (hT : ValidPose3 T) (p q : Vec3) :
    distSq3 (applyPose3 T p) (applyPose3 T q) = (T.scale * T.scale) * distSq3 p q := by
  rw [dist_sq3_def, dist_sq3_def, pose_sub_cancel_trans, adjoint_rtr_norm hT.rot_so3]

end Tawatur.SE3DistViaAdjointDot
