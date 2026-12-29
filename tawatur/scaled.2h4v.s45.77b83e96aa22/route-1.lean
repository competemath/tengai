import Tengai.Algebra.Quaternions

namespace Tawatur.RotorMulConjAssoc

open Tengai.Algebra

theorem rotor_prod_conj_self {p q : Quat} {sp sq : Int}
    (hp : ScaledRotorQ p sp) (hq : ScaledRotorQ q sq) :
    mulQ (mulQ p q) (conjQ (mulQ p q)) = scaleQ ((sp * sq) * (sp * sq)) oneQ := by
  have ep := hp.norm_eq
  have eq := hq.norm_eq
  rw [conj_mul_q, ← mul_q_assoc, mul_q_assoc p q (conjQ q), mul_conj_q_eq_scale_one q, eq]
  have hpull : mulQ (mulQ p (scaleQ (sq * sq) oneQ)) (conjQ p) =
      scaleQ (sq * sq) (mulQ p (conjQ p)) := by
    rw [scale_q_def, one_q_def, mul_q_def, mul_q_def, mul_q_def, scale_q_def]
    exact quat_ext (by grind) (by grind) (by grind) (by grind)
  rw [hpull, mul_conj_q_eq_scale_one p, ep, scale_q_def, scale_q_def, scale_q_def, one_q_def]
  exact quat_ext (by grind) (by grind) (by grind) (by grind)

theorem extract_norm_from_scale_one (r : Quat) (c : Int)
    (h : mulQ r (conjQ r) = scaleQ c oneQ) : normSqQ r = c := by
  rw [mul_conj_q_eq_scale_one r, scale_q_def, scale_q_def, one_q_def] at h
  have hw := congrArg Quat.w h
  dsimp only at hw
  omega

theorem scaled_rotor_mul {p q : Quat} {sp sq : Int}
    (hp : ScaledRotorQ p sp) (hq : ScaledRotorQ q sq) :
    ScaledRotorQ (mulQ p q) (sp * sq) := by
  refine scaled_rotor_intro (Int.mul_nonneg hp.nonneg_scale hq.nonneg_scale) ?_
  exact extract_norm_from_scale_one (mulQ p q) ((sp * sq) * (sp * sq)) (rotor_prod_conj_self hp hq)

end Tawatur.RotorMulConjAssoc
