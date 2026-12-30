import Tengai.Geometry.Vec3

namespace Tawatur.QuatConjVec3Cross

open Tengai.Algebra
open Tengai.Geometry

def qVec (p : Quat) : Vec3 := ⟨p.x, p.y, p.z⟩

def fromScalarVec (s : Int) (v : Vec3) : Quat := ⟨s, v.x, v.y, v.z⟩

theorem conj_from_scalar_vec (s : Int) (v : Vec3) :
    conjQ (fromScalarVec s v) = fromScalarVec s (negV3 v) := by
  dsimp [fromScalarVec]
  rw [conj_q_def, neg_v3_def]

theorem mul_as_dot_cross (p q : Quat) :
    mulQ p q =
      fromScalarVec (p.w * q.w - dot3 (qVec p) (qVec q))
        (addV3 (addV3 (scaleV3 p.w (qVec q)) (scaleV3 q.w (qVec p))) (cross3 (qVec p) (qVec q))) := by
  dsimp [qVec, fromScalarVec]
  rw [mul_q_def, dot3_def, add_v3_def, add_v3_def, scale_v3_def, scale_v3_def, cross3_def]
  exact quat_ext (by grind) (by grind) (by grind) (by grind)

theorem neg_cross_eq_swap (u v : Vec3) :
    cross3 (negV3 u) (negV3 v) = negV3 (cross3 v u) := by
  rw [cross3_anticomm v u, neg_v3_def, neg_v3_def, neg_v3_def, neg_v3_def, cross3_def, cross3_def]
  exact vec3_ext (by grind) (by grind) (by grind)

theorem dot_neg_neg (u v : Vec3) : dot3 (negV3 u) (negV3 v) = dot3 v u := by
  rw [dot3_comm v u, neg_v3_def, neg_v3_def, dot3_def, dot3_def]
  grind

theorem vec_lin_neg_swap (a b : Int) (u v : Vec3) :
    negV3 (addV3 (addV3 (scaleV3 a v) (scaleV3 b u)) (cross3 u v)) =
      addV3 (addV3 (scaleV3 b (negV3 u)) (scaleV3 a (negV3 v))) (cross3 (negV3 v) (negV3 u)) := by
  rw [neg_cross_eq_swap v u, neg_v3_def, neg_v3_def, neg_v3_def, neg_v3_def,
      add_v3_def, add_v3_def, add_v3_def, add_v3_def,
      scale_v3_def, scale_v3_def, scale_v3_def, scale_v3_def]
  exact vec3_ext (by grind) (by grind) (by grind)

theorem conj_mul_q (p q : Quat) : conjQ (mulQ p q) = mulQ (conjQ q) (conjQ p) := by
  rw [mul_as_dot_cross p q, conj_from_scalar_vec, mul_as_dot_cross (conjQ q) (conjQ p)]
  have hqp : qVec (conjQ p) = negV3 (qVec p) := by rw [conj_q_def, neg_v3_def]; rfl
  have hqq : qVec (conjQ q) = negV3 (qVec q) := by rw [conj_q_def, neg_v3_def]; rfl
  have hwp : (conjQ p).w = p.w := by rw [conj_q_def]
  have hwq : (conjQ q).w = q.w := by rw [conj_q_def]
  rw [hqp, hqq, hwp, hwq, dot_neg_neg, ← vec_lin_neg_swap]
  have hc : q.w * p.w = p.w * q.w := by grind
  rw [hc]

end Tawatur.QuatConjVec3Cross
