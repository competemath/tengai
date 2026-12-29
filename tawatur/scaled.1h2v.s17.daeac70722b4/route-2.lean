import Tengai.Geometry.RotationsSO3
import Tengai.Algebra.Quaternions
import Tengai.Bounds.Inequalities

namespace Tawatur.SO3QuatBounds

open Tengai.Algebra
open Tengai.Bounds
open Tengai.Geometry

private theorem pure_quat_cross_col
    (ax ay az bx by_ bz cx cy cz s : Int)
    (ha : ax * ax + ay * ay + az * az = s * s)
    (hb : bx * bx + by_ * by_ + bz * bz = s * s)
    (hc : cx * cx + cy * cy + cz * cz = s * s)
    (hbc : bx * cx + by_ * cy + bz * cz = 0)
    (hdet : ax * (by_ * cz - bz * cy) + ay * (bz * cx - bx * cz) + az * (bx * cy - by_ * cx) = s * s * s) :
    (by_ * cz - bz * cy = s * ax) ∧ (bz * cx - bx * cz = s * ay) ∧ (bx * cy - by_ * cx = s * az) := by
  let qa : Quat := ⟨0, ax, ay, az⟩
  let qb : Quat := ⟨0, bx, by_, bz⟩
  let qc : Quat := ⟨0, cx, cy, cz⟩
  have hna : normSqQ qa = s * s := by rw [norm_sq_q_def]; dsimp only [qa]; omega
  have hnb : normSqQ qb = s * s := by rw [norm_sq_q_def]; dsimp only [qb]; omega
  have hnc : normSqQ qc = s * s := by rw [norm_sq_q_def]; dsimp only [qc]; omega
  have hprod := norm_sq_mul_q qb qc
  rw [hnb, hnc] at hprod
  have hsc := norm_sq_scale_q s qa
  rw [hna] at hsc
  let p : Quat := mulQ qb qc
  have hpw : p.w = 0 := by dsimp only [p]; rw [mul_q_def]; dsimp only [qb, qc]; omega
  have hpx : p.x = by_ * cz - bz * cy := by dsimp only [p]; rw [mul_q_def]; dsimp only [qb, qc]; omega
  have hpy : p.y = bz * cx - bx * cz := by dsimp only [p]; rw [mul_q_def]; dsimp only [qb, qc]; omega
  have hpz : p.z = bx * cy - by_ * cx := by dsimp only [p]; rw [mul_q_def]; dsimp only [qb, qc]; omega
  have hp_norm : p.x * p.x + p.y * p.y + p.z * p.z = (s * s) * (s * s) := by
    have hp0 : normSqQ p = (s * s) * (s * s) := hprod
    rw [norm_sq_q_def, hpw] at hp0
    omega
  let dq : Quat := subQ p (scaleQ s qa)
  have hdq : normSqQ dq = 0 := by
    have hdot : p.x * (s * ax) + p.y * (s * ay) + p.z * (s * az) = (s * s) * (s * s) := by
      rw [hpx, hpy, hpz]
      calc
        (by_ * cz - bz * cy) * (s * ax) + (bz * cx - bx * cz) * (s * ay) + (bx * cy - by_ * cx) * (s * az)
          = s * (ax * (by_ * cz - bz * cy) + ay * (bz * cx - bx * cz) + az * (bx * cy - by_ * cx)) := by
              clear ha hb hc hbc hdet hna hnb hnc hprod hsc hp_norm
              grind
        _ = (s * s) * (s * s) := by
              rw [hdet]
              clear ha hb hc hbc hdet hna hnb hnc hprod hsc hp_norm
              grind
    have hsc2 : (s * ax) * (s * ax) + (s * ay) * (s * ay) + (s * az) * (s * az) = (s * s) * (s * s) := by
      rw [norm_sq_q_def, scale_q_def] at hsc
      dsimp only [qa] at hsc
      omega
    dsimp only [dq]
    rw [norm_sq_q_def, sub_q_def, scale_q_def]
    dsimp only [qa]
    rw [hpw]
    clear ha hb hc hbc hdet hna hnb hnc hprod hsc hpx hpy hpz
    grind
  rw [norm_sq_q_def] at hdq
  have hw := int_sq_nonneg dq.w
  have hx := int_sq_nonneg dq.x
  have hy := int_sq_nonneg dq.y
  have hz := int_sq_nonneg dq.z
  have hxz : dq.x = 0 := by
    have h0 : dq.x * dq.x = 0 := by omega
    rcases Int.mul_eq_zero.mp h0 with h | h <;> exact h
  have hyz : dq.y = 0 := by
    have h0 : dq.y * dq.y = 0 := by omega
    rcases Int.mul_eq_zero.mp h0 with h | h <;> exact h
  have hzz : dq.z = 0 := by
    have h0 : dq.z * dq.z = 0 := by omega
    rcases Int.mul_eq_zero.mp h0 with h | h <;> exact h
  dsimp only [dq] at hxz hyz hzz
  rw [sub_q_def, scale_q_def] at hxz hyz hzz
  dsimp only [qa] at hxz hyz hzz
  rw [hpx] at hxz; rw [hpy] at hyz; rw [hpz] at hzz
  exact ⟨by omega, by omega, by omega⟩

theorem scaled_so3_transpose {R : Mat3} {s : Int} (hR : ScaledSO3 R s) :
    ScaledSO3 (transposeM3 R) s := by
  have ho := hR.orth_left
  rw [transpose_m3_def, mul_m3_def, scale_m3_def, id_m3_def] at ho
  have hr1 := congrArg Mat3.r1 ho
  have hr2 := congrArg Mat3.r2 ho
  have hr3 := congrArg Mat3.r3 ho
  have e11 := congrArg Vec3.x hr1; have e12 := congrArg Vec3.y hr1; have e13 := congrArg Vec3.z hr1
  have e22 := congrArg Vec3.y hr2; have e23 := congrArg Vec3.z hr2
  have e31 := congrArg Vec3.x hr3; have e33 := congrArg Vec3.z hr3
  dsimp only at e11 e12 e13 e22 e23 e31 e33
  have hd := hR.det_eq
  rw [det3_def] at hd
  have ⟨c1x, c1y, c1z⟩ :=
    pure_quat_cross_col R.r1.x R.r2.x R.r3.x R.r1.y R.r2.y R.r3.y R.r1.z R.r2.z R.r3.z s
      (by omega) (by omega) (by omega) (by omega) (by grind)
  have ⟨c2x, c2y, c2z⟩ :=
    pure_quat_cross_col R.r1.y R.r2.y R.r3.y R.r1.z R.r2.z R.r3.z R.r1.x R.r2.x R.r3.x s
      (by omega) (by omega) (by omega) (by omega) (by grind)
  have ⟨c3x, c3y, c3z⟩ :=
    pure_quat_cross_col R.r1.z R.r2.z R.r3.z R.r1.x R.r2.x R.r3.x R.r1.y R.r2.y R.r3.y s
      (by omega) (by omega) (by omega) (by omega) (by grind)
  have hne : s ≠ 0 := Int.ne_of_gt hR.pos_scale
  refine scaled_so3_intro hR.pos_scale ?_ ?_
  · rw [transpose_m3_def, transpose_m3_def, mul_m3_def, scale_m3_def, id_m3_def]
    exact mat3_ext
      (vec3_ext
        (Int.eq_of_mul_eq_mul_left hne (by grind))
        (Int.eq_of_mul_eq_mul_left hne (by grind))
        (Int.eq_of_mul_eq_mul_left hne (by grind)))
      (vec3_ext
        (Int.eq_of_mul_eq_mul_left hne (by grind))
        (Int.eq_of_mul_eq_mul_left hne (by grind))
        (Int.eq_of_mul_eq_mul_left hne (by grind)))
      (vec3_ext
        (Int.eq_of_mul_eq_mul_left hne (by grind))
        (Int.eq_of_mul_eq_mul_left hne (by grind))
        (Int.eq_of_mul_eq_mul_left hne (by grind)))
  · rw [transpose_m3_def, det3_def]
    grind

end Tawatur.SO3QuatBounds
