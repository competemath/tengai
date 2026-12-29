import Tengai.Bounds.ConvexOptimization
import Tengai.Geometry.Vec3

namespace Tawatur.Bregman3PtVec3Axis

open Tengai.Bounds
open Tengai.Geometry

def embedE1 (t : Int) : Vec3 := scaleV3 t e1V3

theorem norm_e1_one : normSq3 e1V3 = 1 := by
  rw [e1_v3_def, norm_sq3_def]
  decide

theorem norm_embed_eq_bregman (u v : Int) :
    normSq3 (embedE1 (u - v)) = bregmanSq u v := by
  dsimp [embedE1]
  rw [norm_sq3_scale, norm_e1_one, bregman_sq_def]
  omega

theorem dot_embed_eq_mul (a b : Int) :
    dot3 (embedE1 a) (embedE1 b) = a * b := by
  dsimp [embedE1]
  rw [dot3_scale_left, dot3_scale_right, dot3_self_eq_norm_sq3, norm_e1_one]
  grind

theorem add_embed_diffs (x y z : Int) :
    addV3 (embedE1 (x - y)) (embedE1 (y - z)) = embedE1 (x - z) := by
  dsimp [embedE1]
  rw [e1_v3_def, scale_v3_def, scale_v3_def, scale_v3_def, add_v3_def]
  exact vec3_ext (by grind) (by grind) (by grind)

theorem bregman_sq_three_point (x y z : Int) :
    bregmanSq x z = bregmanSq x y + bregmanSq y z + 2 * ((x - y) * (y - z)) := by
  rw [← norm_embed_eq_bregman x z, ← norm_embed_eq_bregman x y, ← norm_embed_eq_bregman y z,
      ← add_embed_diffs x y z, norm_sq3_add_expand, dot_embed_eq_mul]

end Tawatur.Bregman3PtVec3Axis
