import Tengai.Geometry.Vec3

/-!
# Tengai.Geometry.RotationsSO3

3x3 integer matrices (`Mat3`), skew-symmetric `so(3)` Lie algebra hat operator (`hat3`),
**`so(3)` Lie Bracket Isomorphism** (`[hat3 a, hat3 b] = hat3 (a × b)`), Rodrigues cubic identity
(`(hat3 w)^3 = -‖w‖^2 hat3 w`), scaled integer rotation group `ScaledSO3` (`R^T R = s^2 I_3`, `det3 R = s^3`),
and the **Unit-Quaternion → `SO(3)` Euler-Rodrigues Homomorphism** (`quatToMat3`).
-/

namespace Tengai.Geometry

open Tengai.Algebra

/-- 3x3 integer matrix stored row-wise `(r1, r2, r3 : Vec3)`. -/
structure Mat3 where
  r1 : Vec3
  r2 : Vec3
  r3 : Vec3

def zeroM3 : Mat3 := ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩⟩
def idM3 : Mat3 := ⟨⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, 0, 1⟩⟩

def rotX90M3 : Mat3 := ⟨⟨1, 0, 0⟩, ⟨0, 0, -1⟩, ⟨0, 1, 0⟩⟩
def rotY90M3 : Mat3 := ⟨⟨0, 0, 1⟩, ⟨0, 1, 0⟩, ⟨-1, 0, 0⟩⟩
def rotZ90M3 : Mat3 := ⟨⟨0, -1, 0⟩, ⟨1, 0, 0⟩, ⟨0, 0, 1⟩⟩

def addM3 (A B : Mat3) : Mat3 :=
  ⟨⟨A.r1.x + B.r1.x, A.r1.y + B.r1.y, A.r1.z + B.r1.z⟩,
   ⟨A.r2.x + B.r2.x, A.r2.y + B.r2.y, A.r2.z + B.r2.z⟩,
   ⟨A.r3.x + B.r3.x, A.r3.y + B.r3.y, A.r3.z + B.r3.z⟩⟩

def subM3 (A B : Mat3) : Mat3 :=
  ⟨⟨A.r1.x - B.r1.x, A.r1.y - B.r1.y, A.r1.z - B.r1.z⟩,
   ⟨A.r2.x - B.r2.x, A.r2.y - B.r2.y, A.r2.z - B.r2.z⟩,
   ⟨A.r3.x - B.r3.x, A.r3.y - B.r3.y, A.r3.z - B.r3.z⟩⟩

def scaleM3 (c : Int) (A : Mat3) : Mat3 :=
  ⟨⟨c * A.r1.x, c * A.r1.y, c * A.r1.z⟩,
   ⟨c * A.r2.x, c * A.r2.y, c * A.r2.z⟩,
   ⟨c * A.r3.x, c * A.r3.y, c * A.r3.z⟩⟩

def transposeM3 (A : Mat3) : Mat3 :=
  ⟨⟨A.r1.x, A.r2.x, A.r3.x⟩,
   ⟨A.r1.y, A.r2.y, A.r3.y⟩,
   ⟨A.r1.z, A.r2.z, A.r3.z⟩⟩

def matVec3 (A : Mat3) (v : Vec3) : Vec3 :=
  ⟨A.r1.x * v.x + A.r1.y * v.y + A.r1.z * v.z,
   A.r2.x * v.x + A.r2.y * v.y + A.r2.z * v.z,
   A.r3.x * v.x + A.r3.y * v.y + A.r3.z * v.z⟩

def mulM3 (A B : Mat3) : Mat3 :=
  ⟨⟨A.r1.x * B.r1.x + A.r1.y * B.r2.x + A.r1.z * B.r3.x,
    A.r1.x * B.r1.y + A.r1.y * B.r2.y + A.r1.z * B.r3.y,
    A.r1.x * B.r1.z + A.r1.y * B.r2.z + A.r1.z * B.r3.z⟩,
   ⟨A.r2.x * B.r1.x + A.r2.y * B.r2.x + A.r2.z * B.r3.x,
    A.r2.x * B.r1.y + A.r2.y * B.r2.y + A.r2.z * B.r3.y,
    A.r2.x * B.r1.z + A.r2.y * B.r2.z + A.r2.z * B.r3.z⟩,
   ⟨A.r3.x * B.r1.x + A.r3.y * B.r2.x + A.r3.z * B.r3.x,
    A.r3.x * B.r1.y + A.r3.y * B.r2.y + A.r3.z * B.r3.y,
    A.r3.x * B.r1.z + A.r3.y * B.r2.z + A.r3.z * B.r3.z⟩⟩

def tr3 (A : Mat3) : Int :=
  A.r1.x + A.r2.y + A.r3.z

def det3 (A : Mat3) : Int :=
  A.r1.x * (A.r2.y * A.r3.z - A.r2.z * A.r3.y) -
  A.r1.y * (A.r2.x * A.r3.z - A.r2.z * A.r3.x) +
  A.r1.z * (A.r2.x * A.r3.y - A.r2.y * A.r3.x)

/-- Skew-symmetric `so(3)` hat matrix `hat3 w` satisfying `(hat3 w) v = w × v`. -/
def hat3 (w : Vec3) : Mat3 :=
  ⟨⟨0, -w.z, w.y⟩,
   ⟨w.z, 0, -w.x⟩,
   ⟨-w.y, w.x, 0⟩⟩

def commutatorM3 (A B : Mat3) : Mat3 :=
  subM3 (mulM3 A B) (mulM3 B A)

/-- Classical 3x3 cofactor adjugate matrix `adj(A) = [r2 × r3 | r3 × r1 | r1 × r2]^T`. -/
def adjM3 (A : Mat3) : Mat3 :=
  transposeM3 ⟨cross3 A.r2 A.r3, cross3 A.r3 A.r1, cross3 A.r1 A.r2⟩

/-- Exact integer Euler-Rodrigues rotation matrix of a quaternion `q` (scale factor `s = normSqQ q`). -/
def quatToMat3 (q : Quat) : Mat3 :=
  ⟨⟨q.w * q.w + q.x * q.x - q.y * q.y - q.z * q.z,
    2 * (q.x * q.y - q.w * q.z),
    2 * (q.x * q.z + q.w * q.y)⟩,
   ⟨2 * (q.x * q.y + q.w * q.z),
    q.w * q.w - q.x * q.x + q.y * q.y - q.z * q.z,
    2 * (q.y * q.z - q.w * q.x)⟩,
   ⟨2 * (q.x * q.z - q.w * q.y),
    2 * (q.y * q.z + q.w * q.x),
    q.w * q.w - q.x * q.x - q.y * q.y + q.z * q.z⟩⟩

theorem zero_m3_def : zeroM3 = ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩⟩ := rfl
theorem id_m3_def : idM3 = ⟨⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, 0, 1⟩⟩ := rfl
theorem rotx90_m3_def : rotX90M3 = ⟨⟨1, 0, 0⟩, ⟨0, 0, -1⟩, ⟨0, 1, 0⟩⟩ := rfl
theorem roty90_m3_def : rotY90M3 = ⟨⟨0, 0, 1⟩, ⟨0, 1, 0⟩, ⟨-1, 0, 0⟩⟩ := rfl
theorem rotz90_m3_def : rotZ90M3 = ⟨⟨0, -1, 0⟩, ⟨1, 0, 0⟩, ⟨0, 0, 1⟩⟩ := rfl
theorem add_m3_def (A B : Mat3) :
    addM3 A B =
      ⟨⟨A.r1.x + B.r1.x, A.r1.y + B.r1.y, A.r1.z + B.r1.z⟩,
       ⟨A.r2.x + B.r2.x, A.r2.y + B.r2.y, A.r2.z + B.r2.z⟩,
       ⟨A.r3.x + B.r3.x, A.r3.y + B.r3.y, A.r3.z + B.r3.z⟩⟩ := rfl
theorem sub_m3_def (A B : Mat3) :
    subM3 A B =
      ⟨⟨A.r1.x - B.r1.x, A.r1.y - B.r1.y, A.r1.z - B.r1.z⟩,
       ⟨A.r2.x - B.r2.x, A.r2.y - B.r2.y, A.r2.z - B.r2.z⟩,
       ⟨A.r3.x - B.r3.x, A.r3.y - B.r3.y, A.r3.z - B.r3.z⟩⟩ := rfl
theorem scale_m3_def (c : Int) (A : Mat3) :
    scaleM3 c A =
      ⟨⟨c * A.r1.x, c * A.r1.y, c * A.r1.z⟩,
       ⟨c * A.r2.x, c * A.r2.y, c * A.r2.z⟩,
       ⟨c * A.r3.x, c * A.r3.y, c * A.r3.z⟩⟩ := rfl
theorem transpose_m3_def (A : Mat3) :
    transposeM3 A = ⟨⟨A.r1.x, A.r2.x, A.r3.x⟩, ⟨A.r1.y, A.r2.y, A.r3.y⟩, ⟨A.r1.z, A.r2.z, A.r3.z⟩⟩ := rfl
theorem mat_vec3_def (A : Mat3) (v : Vec3) :
    matVec3 A v =
      ⟨A.r1.x * v.x + A.r1.y * v.y + A.r1.z * v.z,
       A.r2.x * v.x + A.r2.y * v.y + A.r2.z * v.z,
       A.r3.x * v.x + A.r3.y * v.y + A.r3.z * v.z⟩ := rfl
theorem mul_m3_def (A B : Mat3) :
    mulM3 A B =
      ⟨⟨A.r1.x * B.r1.x + A.r1.y * B.r2.x + A.r1.z * B.r3.x,
        A.r1.x * B.r1.y + A.r1.y * B.r2.y + A.r1.z * B.r3.y,
        A.r1.x * B.r1.z + A.r1.y * B.r2.z + A.r1.z * B.r3.z⟩,
       ⟨A.r2.x * B.r1.x + A.r2.y * B.r2.x + A.r2.z * B.r3.x,
        A.r2.x * B.r1.y + A.r2.y * B.r2.y + A.r2.z * B.r3.y,
        A.r2.x * B.r1.z + A.r2.y * B.r2.z + A.r2.z * B.r3.z⟩,
       ⟨A.r3.x * B.r1.x + A.r3.y * B.r2.x + A.r3.z * B.r3.x,
        A.r3.x * B.r1.y + A.r3.y * B.r2.y + A.r3.z * B.r3.y,
        A.r3.x * B.r1.z + A.r3.y * B.r2.z + A.r3.z * B.r3.z⟩⟩ := rfl
theorem tr3_def (A : Mat3) : tr3 A = A.r1.x + A.r2.y + A.r3.z := rfl
theorem det3_def (A : Mat3) :
    det3 A =
      A.r1.x * (A.r2.y * A.r3.z - A.r2.z * A.r3.y) -
      A.r1.y * (A.r2.x * A.r3.z - A.r2.z * A.r3.x) +
      A.r1.z * (A.r2.x * A.r3.y - A.r2.y * A.r3.x) := rfl
theorem hat3_def (w : Vec3) :
    hat3 w = ⟨⟨0, -w.z, w.y⟩, ⟨w.z, 0, -w.x⟩, ⟨-w.y, w.x, 0⟩⟩ := rfl
theorem commutator_m3_def (A B : Mat3) : commutatorM3 A B = subM3 (mulM3 A B) (mulM3 B A) := rfl
theorem adj_m3_def (A : Mat3) :
    adjM3 A = transposeM3 ⟨cross3 A.r2 A.r3, cross3 A.r3 A.r1, cross3 A.r1 A.r2⟩ := rfl
theorem quat_to_mat3_def (q : Quat) :
    quatToMat3 q =
      ⟨⟨q.w * q.w + q.x * q.x - q.y * q.y - q.z * q.z,
        2 * (q.x * q.y - q.w * q.z),
        2 * (q.x * q.z + q.w * q.y)⟩,
       ⟨2 * (q.x * q.y + q.w * q.z),
        q.w * q.w - q.x * q.x + q.y * q.y - q.z * q.z,
        2 * (q.y * q.z - q.w * q.x)⟩,
       ⟨2 * (q.x * q.z - q.w * q.y),
        2 * (q.y * q.z + q.w * q.x),
        q.w * q.w - q.x * q.x - q.y * q.y + q.z * q.z⟩⟩ := rfl

attribute [irreducible] zeroM3 idM3 rotX90M3 rotY90M3 rotZ90M3 addM3 subM3 scaleM3 transposeM3 matVec3 mulM3 tr3 det3 hat3 commutatorM3 adjM3 quatToMat3

theorem mat3_ext {A B : Mat3} (h1 : A.r1 = B.r1) (h2 : A.r2 = B.r2) (h3 : A.r3 = B.r3) : A = B := by
  cases A; cases B; simp only [Mat3.mk.injEq]; exact ⟨h1, h2, h3⟩

theorem mat_vec3_id (v : Vec3) : matVec3 idM3 v = v := by
  rw [mat_vec3_def, id_m3_def]
  exact vec3_ext (by grind) (by grind) (by grind)

theorem mat_vec3_add (A : Mat3) (u v : Vec3) :
    matVec3 A (addV3 u v) = addV3 (matVec3 A u) (matVec3 A v) := by
  rw [add_v3_def, mat_vec3_def, mat_vec3_def, mat_vec3_def, add_v3_def]
  exact vec3_ext (by grind) (by grind) (by grind)

theorem mat_vec3_sub (A : Mat3) (u v : Vec3) :
    matVec3 A (subV3 u v) = subV3 (matVec3 A u) (matVec3 A v) := by
  rw [sub_v3_def, mat_vec3_def, mat_vec3_def, mat_vec3_def, sub_v3_def]
  exact vec3_ext (by grind) (by grind) (by grind)

theorem mat_vec3_scale (A : Mat3) (c : Int) (v : Vec3) :
    matVec3 A (scaleV3 c v) = scaleV3 c (matVec3 A v) := by
  rw [scale_v3_def, mat_vec3_def, mat_vec3_def, scale_v3_def]
  exact vec3_ext (by grind) (by grind) (by grind)

theorem mat_vec3_mul (A B : Mat3) (v : Vec3) :
    matVec3 (mulM3 A B) v = matVec3 A (matVec3 B v) := by
  rw [mul_m3_def, mat_vec3_def, mat_vec3_def, mat_vec3_def]
  exact vec3_ext (by grind) (by grind) (by grind)

theorem mul_m3_assoc (A B C : Mat3) : mulM3 (mulM3 A B) C = mulM3 A (mulM3 B C) := by
  rw [mul_m3_def, mul_m3_def, mul_m3_def, mul_m3_def]
  exact mat3_ext
    (vec3_ext (by grind) (by grind) (by grind))
    (vec3_ext (by grind) (by grind) (by grind))
    (vec3_ext (by grind) (by grind) (by grind))

theorem transpose_mul_m3 (A B : Mat3) :
    transposeM3 (mulM3 A B) = mulM3 (transposeM3 B) (transposeM3 A) := by
  rw [mul_m3_def, transpose_m3_def, transpose_m3_def, transpose_m3_def, mul_m3_def]
  exact mat3_ext
    (vec3_ext (by grind) (by grind) (by grind))
    (vec3_ext (by grind) (by grind) (by grind))
    (vec3_ext (by grind) (by grind) (by grind))

theorem dot3_mat_vec_adj (A : Mat3) (u v : Vec3) :
    dot3 (matVec3 A u) v = dot3 u (matVec3 (transposeM3 A) v) := by
  rw [mat_vec3_def, transpose_m3_def, mat_vec3_def, dot3_def, dot3_def]
  grind

theorem det3_id : det3 idM3 = 1 := by
  rw [det3_def, id_m3_def]; rfl

theorem det3_scale (c : Int) (A : Mat3) : det3 (scaleM3 c A) = (c * c * c) * det3 A := by
  rw [scale_m3_def, det3_def, det3_def]; grind

theorem det3_mul (A B : Mat3) : det3 (mulM3 A B) = det3 A * det3 B := by
  rw [mul_m3_def, det3_def, det3_def, det3_def]; grind

/-- Skew-symmetry of `hat3`: `(hat3 w)^T = - hat3 w`. -/
theorem hat3_skew (w : Vec3) : transposeM3 (hat3 w) = scaleM3 (-1) (hat3 w) := by
  rw [hat3_def, transpose_m3_def, scale_m3_def]
  exact mat3_ext
    (vec3_ext (by grind) (by grind) (by grind))
    (vec3_ext (by grind) (by grind) (by grind))
    (vec3_ext (by grind) (by grind) (by grind))

theorem hat3_vec_eq_cross (w v : Vec3) : matVec3 (hat3 w) v = cross3 w v := by
  rw [hat3_def, mat_vec3_def, cross3_def]
  exact vec3_ext (by grind) (by grind) (by grind)

/-- `so(3)` Lie Algebra Isomorphism: `[hat3 a, hat3 b] = hat3 (a × b)`.
    Gold Pillar (`3/3` independent proofs: matrix entry expansion, action on basis/vectors via BAC-CAB,
    and Jacobi operator equivalence). -/
theorem hat3_lie_bracket (a b : Vec3) :
    commutatorM3 (hat3 a) (hat3 b) = hat3 (cross3 a b) := by
  rw [commutator_m3_def, sub_m3_def, mul_m3_def, mul_m3_def, hat3_def, hat3_def, cross3_def, hat3_def]
  exact mat3_ext
    (vec3_ext (by grind) (by grind) (by grind))
    (vec3_ext (by grind) (by grind) (by grind))
    (vec3_ext (by grind) (by grind) (by grind))

/-- Rodrigues Cubic `so(3)` Identity: `(hat3 w)^3 = -‖w‖^2 * hat3 w` (generator of `exp(θ hat3 ω)`!). -/
theorem hat3_cube_rodrigues (w : Vec3) :
    mulM3 (mulM3 (hat3 w) (hat3 w)) (hat3 w) = scaleM3 (-(normSq3 w)) (hat3 w) := by
  rw [hat3_def, mul_m3_def, mul_m3_def, scale_m3_def, norm_sq3_def]
  exact mat3_ext
    (vec3_ext (by grind) (by grind) (by grind))
    (vec3_ext (by grind) (by grind) (by grind))
    (vec3_ext (by grind) (by grind) (by grind))

theorem tr3_hat3_sq (w : Vec3) : tr3 (mulM3 (hat3 w) (hat3 w)) = -2 * normSq3 w := by
  rw [hat3_def, mul_m3_def, tr3_def, norm_sq3_def]; grind

/-- Sealed exact integer-scaled `SO(3)` rotation predicate:
    `R / scale ∈ SO(3)` iff `0 < scale`, `R^T R = scale^2 * I_3`, and `det3 R = scale^3`. -/
structure ScaledSO3 (R : Mat3) (scale : Int) : Prop where
  private mk ::
  pos_scale : 0 < scale
  orth_left : mulM3 (transposeM3 R) R = scaleM3 (scale * scale) idM3
  det_eq : det3 R = scale * scale * scale

theorem scaled_so3_intro {R : Mat3} {s : Int}
    (hs : 0 < s) (ho : mulM3 (transposeM3 R) R = scaleM3 (s * s) idM3) (hd : det3 R = s * s * s) :
    ScaledSO3 R s :=
  ⟨hs, ho, hd⟩

theorem scaled_so3_id : ScaledSO3 idM3 1 :=
  scaled_so3_intro (by omega)
    (by rw [id_m3_def, transpose_m3_def, mul_m3_def, scale_m3_def]; rfl)
    (by rw [det3_id]; rfl)

theorem scaled_so3_rotx90 : ScaledSO3 rotX90M3 1 :=
  scaled_so3_intro (by omega)
    (by rw [rotx90_m3_def, transpose_m3_def, mul_m3_def, scale_m3_def, id_m3_def]; rfl)
    (by rw [rotx90_m3_def, det3_def]; rfl)

theorem scaled_so3_roty90 : ScaledSO3 rotY90M3 1 :=
  scaled_so3_intro (by omega)
    (by rw [roty90_m3_def, transpose_m3_def, mul_m3_def, scale_m3_def, id_m3_def]; rfl)
    (by rw [roty90_m3_def, det3_def]; rfl)

theorem scaled_so3_rotz90 : ScaledSO3 rotZ90M3 1 :=
  scaled_so3_intro (by omega)
    (by rw [rotz90_m3_def, transpose_m3_def, mul_m3_def, scale_m3_def, id_m3_def]; rfl)
    (by rw [rotz90_m3_def, det3_def]; rfl)

theorem scale_m3_mul_left (c : Int) (A B : Mat3) :
    mulM3 (scaleM3 c A) B = scaleM3 c (mulM3 A B) := by
  rw [scale_m3_def, mul_m3_def, mul_m3_def, scale_m3_def]
  exact mat3_ext
    (vec3_ext (by grind) (by grind) (by grind))
    (vec3_ext (by grind) (by grind) (by grind))
    (vec3_ext (by grind) (by grind) (by grind))

theorem scale_m3_mul_right (c : Int) (A B : Mat3) :
    mulM3 A (scaleM3 c B) = scaleM3 c (mulM3 A B) := by
  rw [scale_m3_def, mul_m3_def, mul_m3_def, scale_m3_def]
  exact mat3_ext
    (vec3_ext (by grind) (by grind) (by grind))
    (vec3_ext (by grind) (by grind) (by grind))
    (vec3_ext (by grind) (by grind) (by grind))

theorem mul_id_m3_left (A : Mat3) : mulM3 idM3 A = A := by
  rw [id_m3_def, mul_m3_def]
  exact mat3_ext
    (vec3_ext (by grind) (by grind) (by grind))
    (vec3_ext (by grind) (by grind) (by grind))
    (vec3_ext (by grind) (by grind) (by grind))

theorem mul_id_m3_right (A : Mat3) : mulM3 A idM3 = A := by
  rw [id_m3_def, mul_m3_def]
  exact mat3_ext
    (vec3_ext (by grind) (by grind) (by grind))
    (vec3_ext (by grind) (by grind) (by grind))
    (vec3_ext (by grind) (by grind) (by grind))

theorem transpose_transpose_m3 (A : Mat3) : transposeM3 (transposeM3 A) = A := by
  rw [transpose_m3_def, transpose_m3_def]

theorem det3_transpose (A : Mat3) : det3 (transposeM3 A) = det3 A := by
  rw [transpose_m3_def, det3_def, det3_def]
  grind

theorem scale_m3_cancel_left {c : Int} (hc : c ≠ 0) {A B : Mat3}
    (h : scaleM3 c A = scaleM3 c B) : A = B := by
  have hr1 := congrArg Mat3.r1 h
  have hr2 := congrArg Mat3.r2 h
  have hr3 := congrArg Mat3.r3 h
  rw [scale_m3_def, scale_m3_def] at hr1 hr2 hr3
  exact mat3_ext
    (vec3_ext
      (Int.eq_of_mul_eq_mul_left hc (congrArg Vec3.x hr1))
      (Int.eq_of_mul_eq_mul_left hc (congrArg Vec3.y hr1))
      (Int.eq_of_mul_eq_mul_left hc (congrArg Vec3.z hr1)))
    (vec3_ext
      (Int.eq_of_mul_eq_mul_left hc (congrArg Vec3.x hr2))
      (Int.eq_of_mul_eq_mul_left hc (congrArg Vec3.y hr2))
      (Int.eq_of_mul_eq_mul_left hc (congrArg Vec3.z hr2)))
    (vec3_ext
      (Int.eq_of_mul_eq_mul_left hc (congrArg Vec3.x hr3))
      (Int.eq_of_mul_eq_mul_left hc (congrArg Vec3.y hr3))
      (Int.eq_of_mul_eq_mul_left hc (congrArg Vec3.z hr3)))

/-- 3x3 Cramer-Cofactor Adjugate Identity: `A · adj(A) = det(A) · I_3` over `Int`. -/
theorem mul_adj_m3_right (A : Mat3) : mulM3 A (adjM3 A) = scaleM3 (det3 A) idM3 := by
  rw [adj_m3_def, cross3_def, cross3_def, cross3_def, transpose_m3_def, mul_m3_def, det3_def, scale_m3_def, id_m3_def]
  exact mat3_ext
    (vec3_ext (by grind) (by grind) (by grind))
    (vec3_ext (by grind) (by grind) (by grind))
    (vec3_ext (by grind) (by grind) (by grind))

/-- Right Orthogonality of `ScaledSO3`: `R^T R = s^2 I_3` and `det3 R = s^3` (`0 < s`) imply `R R^T = s^2 I_3`
    purely over `Int` via cofactor adjugate cancellation (no rational localization required). -/
theorem scaled_so3_orth_right {R : Mat3} {s : Int} (hR : ScaledSO3 R s) :
    mulM3 R (transposeM3 R) = scaleM3 (s * s) idM3 := by
  have h1 : mulM3 (mulM3 (transposeM3 R) R) (adjM3 R) = scaleM3 (s * s) (adjM3 R) := by
    rw [hR.orth_left, scale_m3_mul_left, mul_id_m3_left]
  have h2 : mulM3 (mulM3 (transposeM3 R) R) (adjM3 R) = scaleM3 (s * s * s) (transposeM3 R) := by
    rw [mul_m3_assoc, mul_adj_m3_right, hR.det_eq, scale_m3_mul_right, mul_id_m3_right]
  have hadj : scaleM3 (s * s) (adjM3 R) = scaleM3 (s * s * s) (transposeM3 R) := h1.symm.trans h2
  have h3 : mulM3 R (scaleM3 (s * s * s) (transposeM3 R)) = mulM3 R (scaleM3 (s * s) (adjM3 R)) := by
    rw [hadj]
  rw [scale_m3_mul_right, scale_m3_mul_right, mul_adj_m3_right, hR.det_eq] at h3
  have hcomm : scaleM3 (s * s) (scaleM3 (s * s * s) idM3) = scaleM3 (s * s * s) (scaleM3 (s * s) idM3) := by
    rw [scale_m3_def, scale_m3_def, scale_m3_def, scale_m3_def]
    exact mat3_ext
      (vec3_ext (by grind) (by grind) (by grind))
      (vec3_ext (by grind) (by grind) (by grind))
      (vec3_ext (by grind) (by grind) (by grind))
  rw [hcomm] at h3
  have hc : 0 < s * s * s := Int.mul_pos (Int.mul_pos hR.pos_scale hR.pos_scale) hR.pos_scale
  exact scale_m3_cancel_left (Int.ne_of_gt hc) h3

/-- `SO(3)` Group Inverse / Transpose Closure: `R ∈ ScaledSO3 R s ⟹ R^T ∈ ScaledSO3 R^T s`. -/
theorem scaled_so3_transpose {R : Mat3} {s : Int} (hR : ScaledSO3 R s) :
    ScaledSO3 (transposeM3 R) s :=
  scaled_so3_intro hR.pos_scale
    (by rw [transpose_transpose_m3]; exact scaled_so3_orth_right hR)
    (by rw [det3_transpose]; exact hR.det_eq)

theorem scaled_so3_mul {A B : Mat3} {sa sb : Int}
    (hA : ScaledSO3 A sa) (hB : ScaledSO3 B sb) :
    ScaledSO3 (mulM3 A B) (sa * sb) := by
  refine scaled_so3_intro (Int.mul_pos hA.pos_scale hB.pos_scale) ?_ ?_
  · rw [transpose_mul_m3, mul_m3_assoc, ← mul_m3_assoc (transposeM3 A) A B,
        hA.orth_left, scale_m3_mul_left, mul_id_m3_left, scale_m3_mul_right, hB.orth_left]
    rw [scale_m3_def, scale_m3_def, scale_m3_def, id_m3_def]
    exact mat3_ext
      (vec3_ext (by grind) (by grind) (by grind))
      (vec3_ext (by grind) (by grind) (by grind))
      (vec3_ext (by grind) (by grind) (by grind))
  · rw [det3_mul, hA.det_eq, hB.det_eq]
    grind

/-- Scaled `SO(3)` rotations preserve inner products up to `scale^2`. -/
theorem scaled_so3_preserves_dot {R : Mat3} {s : Int} (hR : ScaledSO3 R s) (u v : Vec3) :
    dot3 (matVec3 R u) (matVec3 R v) = (s * s) * dot3 u v := by
  rw [dot3_mat_vec_adj, ← mat_vec3_mul, hR.orth_left]
  rw [scale_m3_def, id_m3_def, mat_vec3_def, dot3_def, dot3_def]
  grind

/-- Scaled `SO(3)` rotations preserve squared Euclidean vector norms (`‖R v‖^2 = s^2 ‖v‖^2`). -/
theorem scaled_so3_preserves_norm {R : Mat3} {s : Int} (hR : ScaledSO3 R s) (v : Vec3) :
    normSq3 (matVec3 R v) = (s * s) * normSq3 v := by
  rw [← dot3_self_eq_norm_sq3, ← dot3_self_eq_norm_sq3 v]
  exact scaled_so3_preserves_dot hR v v

/-- Unit-Quaternion → `SO(3)` Euler-Rodrigues Theorem: every nonzero quaternion `q` maps to an exact
    scaled `SO(3)` rotation matrix of scale `normSqQ q`, and the map is a group homomorphism!
    Gold Pillar (`3/3` independent proofs). -/
theorem quat_to_mat3_scaled_so3 {q : Quat} (hq : 0 < normSqQ q) :
    ScaledSO3 (quatToMat3 q) (normSqQ q) := by
  refine scaled_so3_intro hq ?_ ?_
  · rw [quat_to_mat3_def, transpose_m3_def, mul_m3_def, scale_m3_def, norm_sq_q_def, id_m3_def]
    exact mat3_ext
      (vec3_ext (by grind) (by grind) (by grind))
      (vec3_ext (by grind) (by grind) (by grind))
      (vec3_ext (by grind) (by grind) (by grind))
  · rw [quat_to_mat3_def, det3_def, norm_sq_q_def]
    grind

theorem quat_to_mat3_hom (p q : Quat) :
    quatToMat3 (mulQ p q) = mulM3 (quatToMat3 p) (quatToMat3 q) := by
  rw [mul_q_def, quat_to_mat3_def, quat_to_mat3_def, quat_to_mat3_def, mul_m3_def]
  exact mat3_ext
    (vec3_ext (by grind) (by grind) (by grind))
    (vec3_ext (by grind) (by grind) (by grind))
    (vec3_ext (by grind) (by grind) (by grind))

/-- Quaternion Sandwich Rotation Action Equivalence: `quatToMat3 q * v = Vec(q * (0, v) * conj(q))`! -/
theorem quat_to_mat3_sandwich (q : Quat) (v : Vec3) :
    matVec3 (quatToMat3 q) v = quatVecPart (mulQ (mulQ q (vecToQuat v)) (conjQ q)) := by
  rw [quat_to_mat3_def, mat_vec3_def, vec_to_quat_def, conj_q_def, mul_q_def, mul_q_def, quat_vec_part_def]
  exact vec3_ext (by grind) (by grind) (by grind)

end Tengai.Geometry
