import Tengai.Geometry.RotationsSO3

namespace Tawatur.SO3LagrangeFrame

open Tengai.Geometry

private theorem frame_cross_eq
    {a b c : Vec3} {s : Int}
    (ha : normSq3 a = s * s) (hb : normSq3 b = s * s) (hc : normSq3 c = s * s)
    (hbc : dot3 b c = 0) (ht : triple3 a b c = s * s * s) :
    cross3 b c = scaleV3 s a := by
  have hlag := lagrange_vec3 b c
  rw [hbc, hb, hc] at hlag
  have hsc := norm_sq3_scale s a
  rw [ha] at hsc
  have hdot : dot3 (cross3 b c) (scaleV3 s a) = (s * s) * (s * s) := by
    rw [dot3_scale_right, dot3_comm, ← triple3_def, ht]
    grind
  have hsub : normSq3 (subV3 (cross3 b c) (scaleV3 s a)) = 0 := by
    rw [norm_sq3_sub_expand, hsc, hdot]
    omega
  have hz : subV3 (cross3 b c) (scaleV3 s a) = zeroV3 := (norm_sq3_zero_iff _).mp hsub
  rw [sub_v3_def, zero_v3_def] at hz
  have hx := congrArg Vec3.x hz
  have hy := congrArg Vec3.y hz
  have hzz := congrArg Vec3.z hz
  dsimp only at hx hy hzz
  exact vec3_ext (by omega) (by omega) (by omega)

theorem scaled_so3_transpose {R : Mat3} {s : Int} (hR : ScaledSO3 R s) :
    ScaledSO3 (transposeM3 R) s := by
  let u : Vec3 := ⟨R.r1.x, R.r2.x, R.r3.x⟩
  let v : Vec3 := ⟨R.r1.y, R.r2.y, R.r3.y⟩
  let w : Vec3 := ⟨R.r1.z, R.r2.z, R.r3.z⟩
  have ho := hR.orth_left
  rw [transpose_m3_def, mul_m3_def, scale_m3_def, id_m3_def] at ho
  have hr1 := congrArg Mat3.r1 ho
  have hr2 := congrArg Mat3.r2 ho
  have hr3 := congrArg Mat3.r3 ho
  have e11 := congrArg Vec3.x hr1; have e12 := congrArg Vec3.y hr1; have e13 := congrArg Vec3.z hr1
  have e22 := congrArg Vec3.y hr2; have e23 := congrArg Vec3.z hr2
  have e31 := congrArg Vec3.x hr3; have e33 := congrArg Vec3.z hr3
  dsimp only at e11 e12 e13 e22 e23 e31 e33
  have hu : normSq3 u = s * s := by rw [norm_sq3_def]; dsimp only [u]; grind
  have hv : normSq3 v = s * s := by rw [norm_sq3_def]; dsimp only [v]; grind
  have hw : normSq3 w = s * s := by rw [norm_sq3_def]; dsimp only [w]; grind
  have huv : dot3 u v = 0 := by rw [dot3_def]; dsimp only [u, v]; grind
  have hvw : dot3 v w = 0 := by rw [dot3_def]; dsimp only [v, w]; grind
  have hwu : dot3 w u = 0 := by rw [dot3_def]; dsimp only [w, u]; grind
  have hd := hR.det_eq
  rw [det3_def] at hd
  have ht1 : triple3 u v w = s * s * s := by
    rw [triple3_def, cross3_def, dot3_def]
    dsimp only [u, v, w]
    grind
  have ht2 : triple3 v w u = s * s * s := by rw [← triple3_cyclic]; exact ht1
  have ht3 : triple3 w u v = s * s * s := by rw [← triple3_cyclic]; exact ht2
  have hc1 := frame_cross_eq hu hv hw hvw ht1
  have hc2 := frame_cross_eq hv hw hu hwu ht2
  have hc3 := frame_cross_eq hw hu hv huv ht3
  rw [cross3_def, scale_v3_def] at hc1 hc2 hc3
  have c1x := congrArg Vec3.x hc1; have c1y := congrArg Vec3.y hc1; have c1z := congrArg Vec3.z hc1
  have c2x := congrArg Vec3.x hc2; have c2y := congrArg Vec3.y hc2; have c2z := congrArg Vec3.z hc2
  have c3x := congrArg Vec3.x hc3; have c3y := congrArg Vec3.y hc3; have c3z := congrArg Vec3.z hc3
  dsimp only [u, v, w] at c1x c1y c1z c2x c2y c2z c3x c3y c3z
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

end Tawatur.SO3LagrangeFrame
