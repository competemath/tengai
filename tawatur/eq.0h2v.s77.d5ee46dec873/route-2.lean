import Tengai.Geometry.Vec3
import Tengai.Bounds.ConvexOptimization

namespace Tawatur.Lagrange3ViaBinetCauchy

open Tengai.Bounds
open Tengai.Geometry

theorem cross_norm_via_binet (u v : Vec3) :
    normSq3 (cross3 u v) = normSq3 u * normSq3 v - dot3 u v * dot3 v u := by
  rw [← dot3_self_eq_norm_sq3 (cross3 u v), binet_cauchy_three u v u v,
      dot3_self_eq_norm_sq3 u, dot3_self_eq_norm_sq3 v]

theorem dot_sq_symm_bregman (u v : Vec3) :
    bregmanSq (dot3 u v * dot3 v u) (dot3 u v * dot3 u v) = 0 := by
  rw [dot3_comm v u, bregman_sq_self]

theorem lagrange_vec3 (u v : Vec3) :
    normSq3 (cross3 u v) + dot3 u v * dot3 u v = normSq3 u * normSq3 v := by
  have hb := cross_norm_via_binet u v
  have heq := (bregman_sq_zero_iff _ _).mp (dot_sq_symm_bregman u v)
  omega

end Tawatur.Lagrange3ViaBinetCauchy
