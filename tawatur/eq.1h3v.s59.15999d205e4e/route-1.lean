import Tengai.Geometry.RotationsSO3

namespace Tawatur.SO3NormAdjointTranspose

open Tengai.Geometry

theorem scale_id_mat_vec (c : Int) (v : Vec3) :
    matVec3 (scaleM3 c idM3) v = scaleV3 c v := by
  rw [scale_m3_def, id_m3_def, mat_vec3_def, scale_v3_def]
  exact vec3_ext (by grind) (by grind) (by grind)

theorem rtr_action_eq_scale {R : Mat3} {s : Int} (hR : ScaledSO3 R s) (v : Vec3) :
    matVec3 (transposeM3 R) (matVec3 R v) = scaleV3 (s * s) v := by
  rw [← mat_vec3_mul, hR.orth_left, scale_id_mat_vec]

theorem dot_scale_self_eq (c : Int) (v : Vec3) :
    dot3 v (scaleV3 c v) = c * normSq3 v := by
  rw [dot3_scale_right, dot3_self_eq_norm_sq3]

theorem scaled_so3_preserves_norm {R : Mat3} {s : Int} (hR : ScaledSO3 R s) (v : Vec3) :
    normSq3 (matVec3 R v) = (s * s) * normSq3 v := by
  rw [← dot3_self_eq_norm_sq3 (matVec3 R v), dot3_mat_vec_adj,
      rtr_action_eq_scale hR v, dot_scale_self_eq]

end Tawatur.SO3NormAdjointTranspose
