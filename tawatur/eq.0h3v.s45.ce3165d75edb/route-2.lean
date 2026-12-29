import Tengai.Geometry.RotationsSO3

namespace Tawatur.JacobiViaHat3Lie

open Tengai.Geometry

theorem mat3_commutator_jacobi (A B C : Mat3) :
    addM3 (addM3 (commutatorM3 A (commutatorM3 B C))
                 (commutatorM3 B (commutatorM3 C A)))
          (commutatorM3 C (commutatorM3 A B)) = zeroM3 := by
  rw [commutator_m3_def, commutator_m3_def, commutator_m3_def,
      commutator_m3_def, commutator_m3_def, commutator_m3_def,
      sub_m3_def, sub_m3_def, sub_m3_def, sub_m3_def, sub_m3_def, sub_m3_def,
      mul_m3_def, mul_m3_def, mul_m3_def, mul_m3_def, mul_m3_def, mul_m3_def,
      mul_m3_def, mul_m3_def, mul_m3_def, mul_m3_def, mul_m3_def, mul_m3_def,
      add_m3_def, add_m3_def, zero_m3_def]
  exact mat3_ext
    (vec3_ext (by grind) (by grind) (by grind))
    (vec3_ext (by grind) (by grind) (by grind))
    (vec3_ext (by grind) (by grind) (by grind))

theorem hat3_add_hom (a b : Vec3) : addM3 (hat3 a) (hat3 b) = hat3 (addV3 a b) := by
  rw [hat3_def, hat3_def, hat3_def, add_m3_def, add_v3_def]
  exact mat3_ext
    (vec3_ext (by grind) (by grind) (by grind))
    (vec3_ext (by grind) (by grind) (by grind))
    (vec3_ext (by grind) (by grind) (by grind))

theorem hat3_zero_inj {a : Vec3} (h : hat3 a = zeroM3) : a = zeroV3 := by
  rw [hat3_def, zero_m3_def] at h
  have hr1 := congrArg Mat3.r1 h
  have hr2 := congrArg Mat3.r2 h
  have hz := congrArg Vec3.y hr1
  have hy := congrArg Vec3.z hr1
  have hx := congrArg Vec3.z hr2
  dsimp only at hx hy hz
  rw [zero_v3_def]
  exact vec3_ext (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)

theorem jacobi_cross3 (u v w : Vec3) :
    addV3 (addV3 (cross3 u (cross3 v w)) (cross3 v (cross3 w u))) (cross3 w (cross3 u v)) = zeroV3 := by
  apply hat3_zero_inj
  rw [← hat3_add_hom, ← hat3_add_hom,
      ← hat3_lie_bracket u (cross3 v w), ← hat3_lie_bracket v w,
      ← hat3_lie_bracket v (cross3 w u), ← hat3_lie_bracket w u,
      ← hat3_lie_bracket w (cross3 u v), ← hat3_lie_bracket u v]
  exact mat3_commutator_jacobi (hat3 u) (hat3 v) (hat3 w)

end Tawatur.JacobiViaHat3Lie
