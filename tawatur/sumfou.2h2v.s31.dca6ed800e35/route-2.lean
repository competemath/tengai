import Tengai.Geometry.Vec3

namespace Tawatur.EulerFourSqVec3

open Tengai.Algebra
open Tengai.Geometry

theorem vec3_four_sq_combine (a0 b0 : Int) (u v : Vec3) :
    (a0 * b0 - dot3 u v) * (a0 * b0 - dot3 u v) +
      normSq3 (addV3 (addV3 (scaleV3 a0 v) (scaleV3 b0 u)) (cross3 u v)) =
      (a0 * a0 + normSq3 u) * (b0 * b0 + normSq3 v) := by
  rw [norm_sq3_add_expand, dot3_add_left, dot3_scale_left, dot3_scale_left,
      orthogonal3_spec (dot3_cross_orth_right u v),
      orthogonal3_spec (dot3_cross_orth_left u v),
      norm_sq3_add_expand, norm_sq3_scale, norm_sq3_scale,
      dot3_scale_left, dot3_scale_right, dot3_comm v u]
  have hl := lagrange_vec3 u v
  grind

theorem vec3_to_sum_four_nat (s : Int) (w : Vec3) {k : Nat}
    (h : s * s + normSq3 w = (k : Int)) : SumFourSq k := by
  rw [norm_sq3_def] at h
  have hs := nat_abs_sq_eq s
  have hx := nat_abs_sq_eq w.x
  have hy := nat_abs_sq_eq w.y
  have hz := nat_abs_sq_eq w.z
  have hk : (s.natAbs * s.natAbs + w.x.natAbs * w.x.natAbs) +
      (w.y.natAbs * w.y.natAbs + w.z.natAbs * w.z.natAbs) = k := by omega
  rw [← hk]
  exact sum_two_sq_add_to_four (sum_two_sq_intro s.natAbs w.x.natAbs) (sum_two_sq_intro w.y.natAbs w.z.natAbs)

theorem sum_four_sq_mul {m n : Nat} (hm : SumFourSq m) (hn : SumFourSq n) : SumFourSq (m * n) := by
  obtain ⟨a0, a1, a2, a3, ha⟩ := hm.spec
  obtain ⟨b0, b1, b2, b3, hb⟩ := hn.spec
  let u : Vec3 := ⟨(a1 : Int), (a2 : Int), (a3 : Int)⟩
  let v : Vec3 := ⟨(b1 : Int), (b2 : Int), (b3 : Int)⟩
  have hid := vec3_four_sq_combine (a0 : Int) (b0 : Int) u v
  have hrhs : ((a0 : Int) * a0 + normSq3 u) * ((b0 : Int) * b0 + normSq3 v) = ((m * n : Nat) : Int) := by
    dsimp [u, v]; rw [norm_sq3_def, norm_sq3_def, ← ha, ← hb]; grind
  rw [hrhs] at hid
  exact vec3_to_sum_four_nat _ _ hid

end Tawatur.EulerFourSqVec3
