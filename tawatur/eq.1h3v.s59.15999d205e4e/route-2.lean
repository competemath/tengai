import Tengai.Geometry.RotationsSO3
import Tengai.Bounds.ConvexOptimization

namespace Tawatur.SO3NormColumnGram

open Tengai.Bounds
open Tengai.Geometry

theorem extract_rtr_scalars {R : Mat3} {s : Int} (hR : ScaledSO3 R s) :
    (mulM3 (transposeM3 R) R).r1.x = s * s ∧
      (mulM3 (transposeM3 R) R).r1.y = 0 ∧
      (mulM3 (transposeM3 R) R).r1.z = 0 ∧
      (mulM3 (transposeM3 R) R).r2.x = 0 ∧
      (mulM3 (transposeM3 R) R).r2.y = s * s ∧
      (mulM3 (transposeM3 R) R).r2.z = 0 ∧
      (mulM3 (transposeM3 R) R).r3.x = 0 ∧
      (mulM3 (transposeM3 R) R).r3.y = 0 ∧
      (mulM3 (transposeM3 R) R).r3.z = s * s := by
  have ho := hR.orth_left
  rw [ho, scale_m3_def, id_m3_def]
  exact ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩

theorem gram_quadratic_expansion (R : Mat3) (v : Vec3) :
    bregmanSq (normSq3 (matVec3 R v))
      (v.x * v.x * (mulM3 (transposeM3 R) R).r1.x +
       v.y * v.y * (mulM3 (transposeM3 R) R).r2.y +
       v.z * v.z * (mulM3 (transposeM3 R) R).r3.z +
       v.x * v.y * ((mulM3 (transposeM3 R) R).r1.y + (mulM3 (transposeM3 R) R).r2.x) +
       v.x * v.z * ((mulM3 (transposeM3 R) R).r1.z + (mulM3 (transposeM3 R) R).r3.x) +
       v.y * v.z * ((mulM3 (transposeM3 R) R).r2.z + (mulM3 (transposeM3 R) R).r3.y)) = 0 := by
  rw [mat_vec3_def, norm_sq3_def, transpose_m3_def, mul_m3_def, bregman_sq_def]
  grind

theorem scaled_so3_preserves_norm {R : Mat3} {s : Int} (hR : ScaledSO3 R s) (v : Vec3) :
    normSq3 (matVec3 R v) = (s * s) * normSq3 v := by
  have hg := (bregman_sq_zero_iff _ _).mp (gram_quadratic_expansion R v)
  rcases extract_rtr_scalars hR with ⟨h11, h12, h13, h21, h22, h23, h31, h32, h33⟩
  rw [h11, h12, h13, h21, h22, h23, h31, h32, h33] at hg
  rw [hg, norm_sq3_def]
  grind

end Tawatur.SO3NormColumnGram
