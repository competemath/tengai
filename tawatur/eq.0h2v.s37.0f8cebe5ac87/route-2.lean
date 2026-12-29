import Tengai.Geometry.Vec3

namespace Tawatur.QuatNormVec3Lagrange

open Tengai.Algebra
open Tengai.Geometry

def qv (p : Quat) : Vec3 := ⟨p.x, p.y, p.z⟩

theorem norm_sq_q_eq_scalar_vec (p : Quat) :
    normSqQ p = p.w * p.w + normSq3 (qv p) := by
  dsimp [qv]
  rw [norm_sq_q_def, norm_sq3_def]
  grind

theorem mul_q_vec_part (p q : Quat) :
    qv (mulQ p q) = addV3 (addV3 (scaleV3 p.w (qv q)) (scaleV3 q.w (qv p))) (cross3 (qv p) (qv q)) := by
  dsimp [qv]
  rw [mul_q_def, add_v3_def, add_v3_def, scale_v3_def, scale_v3_def, cross3_def]
  exact vec3_ext (by grind) (by grind) (by grind)

theorem mul_q_scalar_part (p q : Quat) :
    (mulQ p q).w = p.w * q.w - dot3 (qv p) (qv q) := by
  dsimp [qv]
  rw [mul_q_def, dot3_def]
  grind

theorem orth_lin_comb_cross (a b : Int) (u v : Vec3) :
    dot3 (addV3 (scaleV3 a v) (scaleV3 b u)) (cross3 u v) = 0 := by
  rw [dot3_add_left, dot3_scale_left, dot3_scale_left,
      orthogonal3_spec (dot3_cross_orth_right u v),
      orthogonal3_spec (dot3_cross_orth_left u v)]
  omega

theorem norm_sq_mul_q (p q : Quat) : normSqQ (mulQ p q) = normSqQ p * normSqQ q := by
  rw [norm_sq_q_eq_scalar_vec (mulQ p q), norm_sq_q_eq_scalar_vec p, norm_sq_q_eq_scalar_vec q,
      mul_q_scalar_part, mul_q_vec_part, norm_sq3_add_expand, orth_lin_comb_cross,
      norm_sq3_add_expand, norm_sq3_scale, norm_sq3_scale,
      dot3_scale_left, dot3_scale_right, dot3_comm (qv q) (qv p)]
  have hl := lagrange_vec3 (qv p) (qv q)
  grind

end Tawatur.QuatNormVec3Lagrange
