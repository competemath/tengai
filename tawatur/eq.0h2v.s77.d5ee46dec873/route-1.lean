import Tengai.Geometry.Vec3

namespace Tawatur.Lagrange3ViaPureQuat

open Tengai.Algebra
open Tengai.Geometry

theorem norm_pure_vec (w : Vec3) : normSqQ (vecToQuat w) = normSq3 w := by
  rw [vec_to_quat_def, norm_sq_q_def, norm_sq3_def]
  grind

theorem norm_pure_prod_decomp (u v : Vec3) :
    normSqQ (mulQ (vecToQuat u) (vecToQuat v)) =
      normSq3 (cross3 u v) + dot3 u v * dot3 u v := by
  rw [pure_quat_mul_eq_dot_cross u v, norm_sq_q_def, norm_sq3_def]
  grind

theorem lagrange_vec3 (u v : Vec3) :
    normSq3 (cross3 u v) + dot3 u v * dot3 u v = normSq3 u * normSq3 v := by
  rw [← norm_pure_prod_decomp u v, norm_sq_mul_q, norm_pure_vec u, norm_pure_vec v]

end Tawatur.Lagrange3ViaPureQuat
