import Tengai.Geometry.Vec3
import Tengai.Bounds.ConvexOptimization

namespace Tawatur.Pythagoras3ViaPureQuatAnticomm

open Tengai.Bounds
open Tengai.Geometry

theorem bregman_coord_pythagoras (u v : Vec3) :
    normSq3 (addV3 u v) =
      bregmanSq u.x (-v.x) + bregmanSq u.y (-v.y) + bregmanSq u.z (-v.z) := by
  rw [add_v3_def, norm_sq3_def, bregman_sq_def, bregman_sq_def, bregman_sq_def]
  grind

theorem bregman_three_pt_sum (u v : Vec3) :
    bregmanSq u.x (-v.x) + bregmanSq u.y (-v.y) + bregmanSq u.z (-v.z) =
      normSq3 u + normSq3 v + 2 * dot3 u v := by
  have h1 := bregman_sq_three_point u.x 0 (-v.x)
  have h2 := bregman_sq_three_point u.y 0 (-v.y)
  have h3 := bregman_sq_three_point u.z 0 (-v.z)
  rw [bregman_sq_def, bregman_sq_def] at h1 h2 h3
  rw [norm_sq3_def, norm_sq3_def, dot3_def, bregman_sq_def, bregman_sq_def, bregman_sq_def] at *
  grind

theorem pythagoras_orthogonal3 {u v : Vec3} (ho : Orthogonal3 u v) :
    normSq3 (addV3 u v) = normSq3 u + normSq3 v := by
  rw [bregman_coord_pythagoras, bregman_three_pt_sum, orthogonal3_spec ho]
  omega

end Tawatur.Pythagoras3ViaPureQuatAnticomm
