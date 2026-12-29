import Tengai.Robotics.SurgicalRCM
import Tengai.Bounds.ConvexOptimization

namespace Tawatur.KeepOutViaLagrangeCross

open Tengai.Bounds
open Tengai.Geometry
open Tengai.Robotics

theorem margin_le_normal_gap {n vessel pt : Vec3} {offset margin : Int}
    (hv : dot3 n vessel + margin ≤ offset) (hp : SeparatingPlane n offset pt) :
    margin ≤ dot3 n (subV3 pt vessel) := by
  have hs := separating_plane_spec hp
  rw [dot3_def] at hv
  rw [dot3_def] at hs
  rw [sub_v3_def, dot3_def]
  grind

theorem sq_mono_nonneg_bregman {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) :
    a * a ≤ b * b := by
  have hd : 0 ≤ (b - a) * (b + a) := Int.mul_nonneg (by omega) (by omega)
  have hb : bregmanSq b a = (b - a) * (b - a) := bregman_sq_def b a
  have hnn := bregman_sq_nonneg b a
  have hex : (b - a) * (b + a) = b * b - a * a := by grind
  omega

theorem cross_nonneg_via_bregman (w : Vec3) : 0 ≤ normSq3 w := by
  rw [norm_sq3_def]
  have h1 := bregman_sq_nonneg w.x 0
  have h2 := bregman_sq_nonneg w.y 0
  have h3 := bregman_sq_nonneg w.z 0
  rw [bregman_sq_def] at h1
  rw [bregman_sq_def] at h2
  rw [bregman_sq_def] at h3
  grind

theorem surgical_plane_keepout_certificate {n vessel pt : Vec3} {offset margin : Int}
    (hm : 0 ≤ margin)
    (hv : dot3 n vessel + margin ≤ offset)
    (hp : SeparatingPlane n offset pt) :
    margin * margin ≤ normSq3 n * distSq3 pt vessel := by
  have hgap := margin_le_normal_gap hv hp
  have hsq := sq_mono_nonneg_bregman hm hgap
  have hl := lagrange_vec3 n (subV3 pt vessel)
  have hc := cross_nonneg_via_bregman (cross3 n (subV3 pt vessel))
  rw [dist_sq3_def]
  omega

end Tawatur.KeepOutViaLagrangeCross
