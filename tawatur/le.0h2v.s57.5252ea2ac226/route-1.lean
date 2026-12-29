import Tengai.Geometry.Vec3
import Tengai.Bounds.HigherNorms

namespace Tawatur.CSVec3ViaBoundsCS3

open Tengai.Bounds
open Tengai.Geometry

theorem dot3_as_sum (u v : Vec3) :
    dot3 u v = u.x * v.x + u.y * v.y + u.z * v.z :=
  dot3_def u v

theorem norm3_as_sum (w : Vec3) :
    normSq3 w = w.x * w.x + w.y * w.y + w.z * w.z :=
  norm_sq3_def w

theorem cauchy_schwarz_vec3 (u v : Vec3) :
    dot3 u v * dot3 u v ≤ normSq3 u * normSq3 v := by
  rw [dot3_as_sum u v, norm3_as_sum u, norm3_as_sum v]
  exact cauchy_schwarz_three u.x u.y u.z v.x v.y v.z

end Tawatur.CSVec3ViaBoundsCS3
