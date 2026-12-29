import Tengai.Geometry.Vec3
import Tengai.Bounds.ConvexOptimization

namespace Tawatur.CSVec3ViaPureQuatBregman

open Tengai.Algebra
open Tengai.Bounds
open Tengai.Geometry

theorem pure_quat_cs_gap (u v : Vec3) :
    normSqQ (mulQ (vecToQuat u) (vecToQuat v)) =
      dot3 u v * dot3 u v +
        bregmanSq (cross3 u v).x 0 +
        bregmanSq (cross3 u v).y 0 +
        bregmanSq (cross3 u v).z 0 := by
  rw [pure_quat_mul_eq_dot_cross u v, norm_sq_q_def,
      bregman_sq_def, bregman_sq_def, bregman_sq_def]
  grind

theorem pure_quat_norm_eq (w : Vec3) : normSqQ (vecToQuat w) = normSq3 w := by
  rw [vec_to_quat_def, norm_sq_q_def, norm_sq3_def]
  grind

theorem cauchy_schwarz_vec3 (u v : Vec3) :
    dot3 u v * dot3 u v ≤ normSq3 u * normSq3 v := by
  have hm := norm_sq_mul_q (vecToQuat u) (vecToQuat v)
  rw [pure_quat_cs_gap u v, pure_quat_norm_eq u, pure_quat_norm_eq v] at hm
  have h1 := bregman_sq_nonneg (cross3 u v).x 0
  have h2 := bregman_sq_nonneg (cross3 u v).y 0
  have h3 := bregman_sq_nonneg (cross3 u v).z 0
  omega

end Tawatur.CSVec3ViaPureQuatBregman
