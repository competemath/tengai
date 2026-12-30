import Tengai.Geometry.Vec3
import Tengai.Bounds.ConvexOptimization

namespace Tawatur.Parallelogram3Bregman1D

open Tengai.Bounds
open Tengai.Geometry

theorem bregman_parallelogram_1d (a b : Int) :
    bregmanSq a (-b) + bregmanSq a b = 2 * (bregmanSq a 0 + bregmanSq b 0) := by
  have h1 := bregman_sq_three_point a 0 (-b)
  have h2 := bregman_sq_three_point a 0 b
  have hs := bregman_sq_symm 0 b
  have hn : bregmanSq 0 (-b) = bregmanSq b 0 := by
    rw [bregman_sq_def, bregman_sq_def]; grind
  rw [hs] at h2
  rw [hn] at h1
  grind

theorem norm3_as_bregman_sum (u v : Vec3) :
    normSq3 (addV3 u v) + normSq3 (subV3 u v) =
      (bregmanSq u.x (-v.x) + bregmanSq u.x v.x) +
      (bregmanSq u.y (-v.y) + bregmanSq u.y v.y) +
      (bregmanSq u.z (-v.z) + bregmanSq u.z v.z) := by
  rw [add_v3_def, sub_v3_def, norm_sq3_def, norm_sq3_def,
      bregman_sq_def, bregman_sq_def, bregman_sq_def,
      bregman_sq_def, bregman_sq_def, bregman_sq_def]
  grind

theorem norm3_origin_bregman (w : Vec3) :
    normSq3 w = bregmanSq w.x 0 + bregmanSq w.y 0 + bregmanSq w.z 0 := by
  rw [norm_sq3_def, bregman_sq_def, bregman_sq_def, bregman_sq_def]
  grind

theorem parallelogram_law_three (u v : Vec3) :
    normSq3 (addV3 u v) + normSq3 (subV3 u v) = 2 * (normSq3 u + normSq3 v) := by
  rw [norm3_as_bregman_sum, bregman_parallelogram_1d u.x v.x,
      bregman_parallelogram_1d u.y v.y, bregman_parallelogram_1d u.z v.z,
      norm3_origin_bregman u, norm3_origin_bregman v]
  omega

end Tawatur.Parallelogram3Bregman1D
