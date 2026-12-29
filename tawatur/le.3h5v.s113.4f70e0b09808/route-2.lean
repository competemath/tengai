import Tengai.Robotics.SurgicalRCM

namespace Tawatur.KeepOutViaPureQuatNorm

open Tengai.Algebra
open Tengai.Geometry
open Tengai.Robotics

theorem quat_prod_bounds_dot_sq (u d : Vec3) :
    dot3 u d * dot3 u d ≤ normSq3 u * normSq3 d := by
  have hm := norm_sq_mul_q (vecToQuat u) (vecToQuat d)
  have hnn : 0 ≤ normSqQ ⟨0, (cross3 u d).x, (cross3 u d).y, (cross3 u d).z⟩ := norm_sq_q_nonneg _
  rw [pure_quat_mul_eq_dot_cross u d, vec_to_quat_def, vec_to_quat_def,
      norm_sq_q_def, norm_sq_q_def, norm_sq_q_def] at hm
  rw [norm_sq_q_def] at hnn
  rw [norm_sq3_def, norm_sq3_def]
  dsimp only at hm hnn
  grind

theorem plane_margin_sq_le_dot_sq {n vessel pt : Vec3} {offset margin : Int}
    (hm : 0 ≤ margin)
    (hv : dot3 n vessel + margin ≤ offset)
    (hp : SeparatingPlane n offset pt) :
    margin * margin ≤ dot3 n (subV3 pt vessel) * dot3 n (subV3 pt vessel) := by
  have hs := separating_plane_spec hp
  have hlin : dot3 n (subV3 pt vessel) = dot3 n pt - dot3 n vessel := by
    rw [sub_v3_def, dot3_def, dot3_def, dot3_def]; grind
  have hd : 0 ≤ (dot3 n (subV3 pt vessel) - margin) * (dot3 n (subV3 pt vessel) + margin) :=
    Int.mul_nonneg (by omega) (by omega)
  have hex : (dot3 n (subV3 pt vessel) - margin) * (dot3 n (subV3 pt vessel) + margin) =
      dot3 n (subV3 pt vessel) * dot3 n (subV3 pt vessel) - margin * margin := by grind
  omega

theorem surgical_plane_keepout_certificate {n vessel pt : Vec3} {offset margin : Int}
    (hm : 0 ≤ margin)
    (hv : dot3 n vessel + margin ≤ offset)
    (hp : SeparatingPlane n offset pt) :
    margin * margin ≤ normSq3 n * distSq3 pt vessel := by
  have h1 := plane_margin_sq_le_dot_sq hm hv hp
  have h2 := quat_prod_bounds_dot_sq n (subV3 pt vessel)
  rw [dist_sq3_def]
  omega

end Tawatur.KeepOutViaPureQuatNorm
