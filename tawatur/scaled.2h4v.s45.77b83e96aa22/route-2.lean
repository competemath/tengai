import Tengai.Geometry.Vec3

namespace Tawatur.RotorMulVec3Lagrange

open Tengai.Algebra
open Tengai.Geometry

def vecOfQ (r : Quat) : Vec3 := ⟨r.x, r.y, r.z⟩

theorem norm_q_via_vec3 (r : Quat) : normSqQ r = r.w * r.w + normSq3 (vecOfQ r) := by
  dsimp [vecOfQ]
  rw [norm_sq_q_def, norm_sq3_def]
  grind

theorem mul_q_norm_via_lagrange (p q : Quat) :
    normSqQ (mulQ p q) =
      (p.w * p.w + normSq3 (vecOfQ p)) * (q.w * q.w + normSq3 (vecOfQ q)) := by
  have hl := lagrange_vec3 (vecOfQ p) (vecOfQ q)
  dsimp [vecOfQ] at hl ⊢
  rw [cross3_def, dot3_def, norm_sq3_def, norm_sq3_def, norm_sq3_def] at hl
  rw [mul_q_def, norm_sq_q_def, norm_sq3_def, norm_sq3_def]
  grind

theorem scaled_rotor_mul {p q : Quat} {sp sq : Int}
    (hp : ScaledRotorQ p sp) (hq : ScaledRotorQ q sq) :
    ScaledRotorQ (mulQ p q) (sp * sq) := by
  refine scaled_rotor_intro (Int.mul_nonneg hp.nonneg_scale hq.nonneg_scale) ?_
  rw [mul_q_norm_via_lagrange p q, ← norm_q_via_vec3 p, ← norm_q_via_vec3 q, hp.norm_eq, hq.norm_eq]
  grind

end Tawatur.RotorMulVec3Lagrange
