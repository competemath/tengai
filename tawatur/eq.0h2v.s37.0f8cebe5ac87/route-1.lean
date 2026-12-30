import Tengai.Algebra.Quaternions

namespace Tawatur.QuatNormConjAssoc

open Tengai.Algebra

theorem mul_scale_one_right (p : Quat) (c : Int) :
    mulQ p (scaleQ c oneQ) = scaleQ c p := by
  rw [scale_q_def, one_q_def, mul_q_def, scale_q_def]
  exact quat_ext (by grind) (by grind) (by grind) (by grind)

theorem mul_scale_left_pull (c : Int) (p q : Quat) :
    mulQ (scaleQ c p) q = scaleQ c (mulQ p q) := by
  rw [scale_q_def, mul_q_def, mul_q_def, scale_q_def]
  exact quat_ext (by grind) (by grind) (by grind) (by grind)

theorem scale_scale_one (a b : Int) :
    scaleQ a (scaleQ b oneQ) = scaleQ (b * a) oneQ := by
  rw [scale_q_def, scale_q_def, scale_q_def, one_q_def]
  exact quat_ext (by grind) (by grind) (by grind) (by grind)

theorem scale_one_w_inj {a b : Int} (h : scaleQ a oneQ = scaleQ b oneQ) : a = b := by
  rw [scale_q_def, scale_q_def, one_q_def] at h
  have hw := congrArg Quat.w h
  dsimp only at hw
  omega

theorem norm_sq_mul_q (p q : Quat) : normSqQ (mulQ p q) = normSqQ p * normSqQ q := by
  apply scale_one_w_inj
  rw [← mul_conj_q_eq_scale_one (mulQ p q), conj_mul_q, ← mul_q_assoc,
      mul_q_assoc p q (conjQ q), mul_conj_q_eq_scale_one q, mul_scale_one_right,
      mul_scale_left_pull, mul_conj_q_eq_scale_one p, scale_scale_one]

end Tawatur.QuatNormConjAssoc
