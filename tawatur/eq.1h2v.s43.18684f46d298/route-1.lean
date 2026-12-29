import Tengai.Geometry.Vec3
import Tengai.Bounds.ConvexOptimization

namespace Tawatur.Pythagoras3ViaParallelogramSub

open Tengai.Bounds
open Tengai.Geometry

theorem orth_sub_norm_eq {u v : Vec3} (ho : Orthogonal3 u v) :
    distSq3 u v = normSq3 u + normSq3 v := by
  rw [dist_sq3_def, norm_sq3_sub_expand, orthogonal3_spec ho]
  omega

theorem cancel_add_via_bregman {a b : Int} (h1 : a + b = 2 * b) : a = b := by
  have hb : bregmanSq a b = 0 := by
    rw [bregman_sq_def]
    grind
  exact (bregman_sq_zero_iff a b).mp hb

theorem pythagoras_orthogonal3 {u v : Vec3} (ho : Orthogonal3 u v) :
    normSq3 (addV3 u v) = normSq3 u + normSq3 v := by
  have hp := parallelogram_law_three u v
  have hd := orth_sub_norm_eq ho
  rw [dist_sq3_def] at hd
  rw [hd] at hp
  exact cancel_add_via_bregman hp

end Tawatur.Pythagoras3ViaParallelogramSub
