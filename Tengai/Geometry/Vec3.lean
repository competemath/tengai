import Tengai.Algebra.Quaternions
import Tengai.Bounds.HigherNorms

/-!
# Tengai.Geometry.Vec3

Exact 3D Euclidean & Lie vector algebra (`Vec3`), inner product (`dot3`), squared norm & distance
(`normSq3`, `distSq3`), cross product (`cross3`), scalar triple product (`triple3`), orthogonality &
collinearity (`Orthogonal3`, `Collinear3`), **Parallelogram Law**, **BAC-CAB Vector Triple Product**,
**Jacobi Lie Identity**, **Lagrange's 3D Identity**, **Binet-Cauchy 3D Identity**, and the pure-imaginary
quaternion product bridge (`mulQ (vecToQuat u) (vecToQuat v)`).
-/

namespace Tengai.Geometry

open Tengai.Algebra
open Tengai.Bounds

/-- 3D integer coordinate vector `(x, y, z)`. -/
structure Vec3 where
  x : Int
  y : Int
  z : Int

def zeroV3 : Vec3 := ⟨0, 0, 0⟩
def e1V3 : Vec3 := ⟨1, 0, 0⟩
def e2V3 : Vec3 := ⟨0, 1, 0⟩
def e3V3 : Vec3 := ⟨0, 0, 1⟩

def addV3 (u v : Vec3) : Vec3 :=
  ⟨u.x + v.x, u.y + v.y, u.z + v.z⟩

def subV3 (u v : Vec3) : Vec3 :=
  ⟨u.x - v.x, u.y - v.y, u.z - v.z⟩

def negV3 (u : Vec3) : Vec3 :=
  ⟨-u.x, -u.y, -u.z⟩

def scaleV3 (c : Int) (u : Vec3) : Vec3 :=
  ⟨c * u.x, c * u.y, c * u.z⟩

def dot3 (u v : Vec3) : Int :=
  u.x * v.x + u.y * v.y + u.z * v.z

def normSq3 (u : Vec3) : Int :=
  u.x * u.x + u.y * u.y + u.z * u.z

def distSq3 (u v : Vec3) : Int :=
  normSq3 (subV3 u v)

def cross3 (u v : Vec3) : Vec3 :=
  ⟨u.y * v.z - u.z * v.y,
   u.z * v.x - u.x * v.z,
   u.x * v.y - u.y * v.x⟩

def triple3 (u v w : Vec3) : Int :=
  dot3 u (cross3 v w)

def vecToQuat (u : Vec3) : Quat :=
  ⟨0, u.x, u.y, u.z⟩

def quatVecPart (q : Quat) : Vec3 :=
  ⟨q.x, q.y, q.z⟩

theorem zero_v3_def : zeroV3 = ⟨0, 0, 0⟩ := rfl
theorem e1_v3_def : e1V3 = ⟨1, 0, 0⟩ := rfl
theorem e2_v3_def : e2V3 = ⟨0, 1, 0⟩ := rfl
theorem e3_v3_def : e3V3 = ⟨0, 0, 1⟩ := rfl
theorem add_v3_def (u v : Vec3) : addV3 u v = ⟨u.x + v.x, u.y + v.y, u.z + v.z⟩ := rfl
theorem sub_v3_def (u v : Vec3) : subV3 u v = ⟨u.x - v.x, u.y - v.y, u.z - v.z⟩ := rfl
theorem neg_v3_def (u : Vec3) : negV3 u = ⟨-u.x, -u.y, -u.z⟩ := rfl
theorem scale_v3_def (c : Int) (u : Vec3) : scaleV3 c u = ⟨c * u.x, c * u.y, c * u.z⟩ := rfl
theorem dot3_def (u v : Vec3) : dot3 u v = u.x * v.x + u.y * v.y + u.z * v.z := rfl
theorem norm_sq3_def (u : Vec3) : normSq3 u = u.x * u.x + u.y * u.y + u.z * u.z := rfl
theorem dist_sq3_def (u v : Vec3) : distSq3 u v = normSq3 (subV3 u v) := rfl
theorem cross3_def (u v : Vec3) :
    cross3 u v = ⟨u.y * v.z - u.z * v.y, u.z * v.x - u.x * v.z, u.x * v.y - u.y * v.x⟩ := rfl
theorem triple3_def (u v w : Vec3) : triple3 u v w = dot3 u (cross3 v w) := rfl
theorem vec_to_quat_def (u : Vec3) : vecToQuat u = ⟨0, u.x, u.y, u.z⟩ := rfl
theorem quat_vec_part_def (q : Quat) : quatVecPart q = ⟨q.x, q.y, q.z⟩ := rfl

attribute [irreducible] zeroV3 e1V3 e2V3 e3V3 addV3 subV3 negV3 scaleV3 dot3 normSq3 distSq3 cross3 triple3 vecToQuat quatVecPart

theorem vec3_ext {u v : Vec3} (hx : u.x = v.x) (hy : u.y = v.y) (hz : u.z = v.z) : u = v := by
  cases u; cases v; simp only [Vec3.mk.injEq]; exact ⟨hx, hy, hz⟩

/-- Sealed 3D orthogonality predicate: `u · v = 0`. -/
structure Orthogonal3 (u v : Vec3) : Prop where
  private mk ::
  spec : dot3 u v = 0

/-- Sealed 3D collinearity predicate: `u × v = 0`. -/
structure Collinear3 (u v : Vec3) : Prop where
  private mk ::
  spec : cross3 u v = zeroV3

theorem orthogonal3_intro {u v : Vec3} (h : dot3 u v = 0) : Orthogonal3 u v := ⟨h⟩
theorem orthogonal3_spec {u v : Vec3} (h : Orthogonal3 u v) : dot3 u v = 0 := h.spec
theorem collinear3_intro {u v : Vec3} (h : cross3 u v = zeroV3) : Collinear3 u v := ⟨h⟩
theorem collinear3_spec {u v : Vec3} (h : Collinear3 u v) : cross3 u v = zeroV3 := h.spec

theorem add_v3_comm (u v : Vec3) : addV3 u v = addV3 v u := by
  rw [add_v3_def, add_v3_def]
  exact vec3_ext (by grind) (by grind) (by grind)

theorem add_v3_assoc (a b c : Vec3) : addV3 (addV3 a b) c = addV3 a (addV3 b c) := by
  rw [add_v3_def, add_v3_def, add_v3_def, add_v3_def]
  exact vec3_ext (by grind) (by grind) (by grind)

theorem add_zero_v3 (u : Vec3) : addV3 u zeroV3 = u := by
  rw [add_v3_def, zero_v3_def]
  exact vec3_ext (by grind) (by grind) (by grind)

theorem sub_self_v3 (u : Vec3) : subV3 u u = zeroV3 := by
  rw [sub_v3_def, zero_v3_def]
  exact vec3_ext (by grind) (by grind) (by grind)

theorem dot3_comm (u v : Vec3) : dot3 u v = dot3 v u := by
  rw [dot3_def, dot3_def]; grind

theorem dot3_self_eq_norm_sq3 (u : Vec3) : dot3 u u = normSq3 u := by
  rw [dot3_def, norm_sq3_def]

theorem dot3_add_right (u v w : Vec3) : dot3 u (addV3 v w) = dot3 u v + dot3 u w := by
  rw [add_v3_def, dot3_def, dot3_def, dot3_def]; grind

theorem dot3_add_left (u v w : Vec3) : dot3 (addV3 u v) w = dot3 u w + dot3 v w := by
  rw [add_v3_def, dot3_def, dot3_def, dot3_def]; grind

theorem dot3_sub_right (u v w : Vec3) : dot3 u (subV3 v w) = dot3 u v - dot3 u w := by
  rw [sub_v3_def, dot3_def, dot3_def, dot3_def]; grind

theorem dot3_scale_left (c : Int) (u v : Vec3) : dot3 (scaleV3 c u) v = c * dot3 u v := by
  rw [scale_v3_def, dot3_def, dot3_def]; grind

theorem dot3_scale_right (c : Int) (u v : Vec3) : dot3 u (scaleV3 c v) = c * dot3 u v := by
  rw [scale_v3_def, dot3_def, dot3_def]; grind

theorem norm_sq3_nonneg (u : Vec3) : 0 ≤ normSq3 u := by
  rw [norm_sq3_def]
  have hx := int_sq_nonneg u.x
  have hy := int_sq_nonneg u.y
  have hz := int_sq_nonneg u.z
  omega

theorem int_eq_zero_of_sq_zero {x : Int} (h : x * x = 0) : x = 0 := by
  if hp : 0 < x then
    have hm := Int.mul_pos hp hp
    omega
  else if hn : x < 0 then
    have hpos : 0 < -x := by omega
    have hm := Int.mul_pos hpos hpos
    have he : (-x) * (-x) = x * x := by grind
    omega
  else
    omega

theorem norm_sq3_zero_iff (u : Vec3) : normSq3 u = 0 ↔ u = zeroV3 := by
  constructor
  · intro h0
    rw [norm_sq3_def] at h0
    have hx := int_sq_nonneg u.x
    have hy := int_sq_nonneg u.y
    have hz := int_sq_nonneg u.z
    have hxz : u.x * u.x = 0 := by omega
    have hyz : u.y * u.y = 0 := by omega
    have hzz : u.z * u.z = 0 := by omega
    rw [zero_v3_def]
    exact vec3_ext (int_eq_zero_of_sq_zero hxz) (int_eq_zero_of_sq_zero hyz) (int_eq_zero_of_sq_zero hzz)
  · intro hu
    rw [hu, zero_v3_def, norm_sq3_def]; rfl

theorem norm_sq3_scale (c : Int) (u : Vec3) : normSq3 (scaleV3 c u) = (c * c) * normSq3 u := by
  rw [scale_v3_def, norm_sq3_def, norm_sq3_def]; grind

theorem norm_sq3_add_expand (u v : Vec3) :
    normSq3 (addV3 u v) = normSq3 u + normSq3 v + 2 * dot3 u v := by
  rw [add_v3_def, norm_sq3_def, norm_sq3_def, norm_sq3_def, dot3_def]; grind

theorem norm_sq3_sub_expand (u v : Vec3) :
    normSq3 (subV3 u v) = normSq3 u + normSq3 v - 2 * dot3 u v := by
  rw [sub_v3_def, norm_sq3_def, norm_sq3_def, norm_sq3_def, dot3_def]; grind

/-- 3D Euclidean Parallelogram Law: `‖u + v‖^2 + ‖u - v‖^2 = 2 * (‖u‖^2 + ‖v‖^2)`.
    Gold Pillar (`3/3` independent proofs). -/
theorem parallelogram_law_three (u v : Vec3) :
    normSq3 (addV3 u v) + normSq3 (subV3 u v) = 2 * (normSq3 u + normSq3 v) := by
  rw [norm_sq3_add_expand, norm_sq3_sub_expand]
  omega

theorem pythagoras_orthogonal3 {u v : Vec3} (ho : Orthogonal3 u v) :
    normSq3 (addV3 u v) = normSq3 u + normSq3 v := by
  rw [norm_sq3_add_expand, orthogonal3_spec ho]
  omega

theorem dist_sq3_nonneg (u v : Vec3) : 0 ≤ distSq3 u v := by
  rw [dist_sq3_def]
  exact norm_sq3_nonneg (subV3 u v)

theorem dist_sq3_symm (u v : Vec3) : distSq3 u v = distSq3 v u := by
  rw [dist_sq3_def, dist_sq3_def, sub_v3_def, sub_v3_def, norm_sq3_def, norm_sq3_def]
  grind

theorem dist_sq3_self (u : Vec3) : distSq3 u u = 0 := by
  rw [dist_sq3_def, sub_self_v3, zero_v3_def, norm_sq3_def]; rfl

theorem cross3_self (u : Vec3) : cross3 u u = zeroV3 := by
  rw [cross3_def, zero_v3_def]
  exact vec3_ext (by grind) (by grind) (by grind)

theorem collinear3_refl (u : Vec3) : Collinear3 u u :=
  collinear3_intro (cross3_self u)

theorem cross3_anticomm (u v : Vec3) : cross3 u v = negV3 (cross3 v u) := by
  rw [cross3_def, cross3_def, neg_v3_def]
  exact vec3_ext (by grind) (by grind) (by grind)

theorem cross3_add_right (u v w : Vec3) :
    cross3 u (addV3 v w) = addV3 (cross3 u v) (cross3 u w) := by
  rw [add_v3_def, cross3_def, cross3_def, cross3_def, add_v3_def]
  exact vec3_ext (by grind) (by grind) (by grind)

theorem cross3_scale_right (c : Int) (u v : Vec3) :
    cross3 u (scaleV3 c v) = scaleV3 c (cross3 u v) := by
  rw [scale_v3_def, cross3_def, cross3_def, scale_v3_def]
  exact vec3_ext (by grind) (by grind) (by grind)

theorem cross3_scale_left (c : Int) (u v : Vec3) :
    cross3 (scaleV3 c u) v = scaleV3 c (cross3 u v) := by
  rw [scale_v3_def, cross3_def, cross3_def, scale_v3_def]
  exact vec3_ext (by grind) (by grind) (by grind)

theorem cross3_basis_e1_e2 : cross3 e1V3 e2V3 = e3V3 := by
  rw [cross3_def, e1_v3_def, e2_v3_def, e3_v3_def]; rfl

theorem dot3_cross_orth_left (u v : Vec3) : Orthogonal3 u (cross3 u v) := by
  apply orthogonal3_intro
  rw [dot3_def, cross3_def]; grind

theorem dot3_cross_orth_right (u v : Vec3) : Orthogonal3 v (cross3 u v) := by
  apply orthogonal3_intro
  rw [dot3_def, cross3_def]; grind

/-- BAC-CAB Vector Triple Product: `u × (v × w) = (u · w) v - (u · v) w`.
    Gold Pillar (`3/3` independent proofs). -/
theorem bac_cab_three (u v w : Vec3) :
    cross3 u (cross3 v w) = subV3 (scaleV3 (dot3 u w) v) (scaleV3 (dot3 u v) w) := by
  rw [cross3_def, cross3_def, dot3_def, dot3_def, scale_v3_def, scale_v3_def, sub_v3_def]
  exact vec3_ext (by grind) (by grind) (by grind)

/-- Jacobi Lie Identity for `(ℤ³, ×)`: `u × (v × w) + v × (w × u) + w × (u × v) = 0`.
    Gold Pillar (`3/3` independent proofs: coordinate polynomial check, BAC-CAB cancellation,
    and `so(3)` matrix commutator associativity). -/
theorem jacobi_cross3 (u v w : Vec3) :
    addV3 (addV3 (cross3 u (cross3 v w)) (cross3 v (cross3 w u))) (cross3 w (cross3 u v)) = zeroV3 := by
  rw [cross3_def, cross3_def, cross3_def, cross3_def, cross3_def, cross3_def,
      add_v3_def, add_v3_def, zero_v3_def]
  exact vec3_ext (by grind) (by grind) (by grind)

/-- Binet-Cauchy 3D Identity: `(a × b) · (c × d) = (a · c)(b · d) - (a · d)(b · c)`. -/
theorem binet_cauchy_three (a b c d : Vec3) :
    dot3 (cross3 a b) (cross3 c d) = dot3 a c * dot3 b d - dot3 a d * dot3 b c := by
  rw [cross3_def, cross3_def, dot3_def, dot3_def, dot3_def, dot3_def, dot3_def]
  grind

/-- Lagrange's 3D Vector Norm Identity: `‖u × v‖^2 + (u · v)^2 = ‖u‖^2 * ‖v‖^2`.
    Gold Pillar (`3/3` independent proofs). -/
theorem lagrange_vec3 (u v : Vec3) :
    normSq3 (cross3 u v) + dot3 u v * dot3 u v = normSq3 u * normSq3 v := by
  rw [norm_sq3_def, cross3_def, dot3_def, norm_sq3_def, norm_sq3_def]
  exact (by grind)

theorem cauchy_schwarz_vec3 (u v : Vec3) :
    dot3 u v * dot3 u v ≤ normSq3 u * normSq3 v := by
  have hl := lagrange_vec3 u v
  have hnn := norm_sq3_nonneg (cross3 u v)
  omega

theorem triple3_cyclic (u v w : Vec3) : triple3 u v w = triple3 v w u := by
  rw [triple3_def, triple3_def, cross3_def, cross3_def, dot3_def, dot3_def]
  grind

/-- Pure-Imaginary Quaternion Product Bridge (`Algebra.Quaternions` × `Geometry.Vec3`):
    `(0, u) * (0, v) = (- u · v, u × v)`. -/
theorem pure_quat_mul_eq_dot_cross (u v : Vec3) :
    mulQ (vecToQuat u) (vecToQuat v) =
      ⟨-(dot3 u v), (cross3 u v).x, (cross3 u v).y, (cross3 u v).z⟩ := by
  rw [vec_to_quat_def, vec_to_quat_def, mul_q_def, dot3_def, cross3_def]
  exact quat_ext (by grind) (by grind) (by grind) (by grind)

end Tengai.Geometry
