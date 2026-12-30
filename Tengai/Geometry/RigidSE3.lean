import Tengai.Geometry.RotationsSO3

/-!
# Tengai.Geometry.RigidSE3

Exact integer-scaled 3D Special Euclidean rigid-body group `SE(3)` (`Pose3`, `ValidPose3`),
group composition & inverse (`composePose3`, `invPose3`), **`SE(3)` Euclidean Distance Isometry Theorem**
(`se3_preserves_dist_sq`, Gold Pillar `3/3`), spatial twists (`Twist3` ∈ `se(3)`) & wrenches (`Wrench3`),
and spatial wrench-twist power invariance under rigid `SO(3)` frame transformations.
-/

namespace Tengai.Geometry

/-- Scaled rigid-body pose `(R, t, scale)` representing `x ↦ (R x + t) / scale` in `SE(3)`. -/
structure Pose3 where
  rot : Mat3
  trans : Vec3
  scale : Int

def idPose3 : Pose3 := ⟨idM3, zeroV3, 1⟩

def applyPose3 (T : Pose3) (p : Vec3) : Vec3 :=
  addV3 (matVec3 T.rot p) T.trans

def composePose3 (T1 T2 : Pose3) : Pose3 :=
  ⟨mulM3 T1.rot T2.rot, addV3 (matVec3 T1.rot T2.trans) (scaleV3 T2.scale T1.trans), T1.scale * T2.scale⟩

/-- Scaled inverse pose: `invPose3 T` has scale `T.scale^2`? Better: `R^T` has scale `s`, so
    `R^T (R p + t) - R^T t = s^2 p`, meaning `⟨transposeM3 T.rot, negV3 (matVec3 (transposeM3 T.rot) T.trans), T.scale⟩`
    composed with `T` gives `scale^2 * p`! -/
def adjInvPose3 (T : Pose3) : Pose3 :=
  ⟨transposeM3 T.rot, negV3 (matVec3 (transposeM3 T.rot) T.trans), T.scale⟩

/-- Spatial velocity twist `(omega, vel)` in `se(3)`. -/
structure Twist3 where
  omega : Vec3
  vel : Vec3

/-- Spatial force/torque wrench `(torque, force)` in `se(3)*`. -/
structure Wrench3 where
  torque : Vec3
  force : Vec3

def wrenchPower (tw : Twist3) (wr : Wrench3) : Int :=
  dot3 tw.omega wr.torque + dot3 tw.vel wr.force

def rotateTwist3 (R : Mat3) (tw : Twist3) : Twist3 :=
  ⟨matVec3 R tw.omega, matVec3 R tw.vel⟩

def rotateWrench3 (R : Mat3) (wr : Wrench3) : Wrench3 :=
  ⟨matVec3 R wr.torque, matVec3 R wr.force⟩

def screwPointVel3 (tw : Twist3) (pt : Vec3) : Vec3 :=
  addV3 (cross3 tw.omega pt) tw.vel

theorem id_pose3_def : idPose3 = ⟨idM3, zeroV3, 1⟩ := rfl
theorem apply_pose3_def (T : Pose3) (p : Vec3) : applyPose3 T p = addV3 (matVec3 T.rot p) T.trans := rfl
theorem compose_pose3_def (T1 T2 : Pose3) :
    composePose3 T1 T2 =
      ⟨mulM3 T1.rot T2.rot, addV3 (matVec3 T1.rot T2.trans) (scaleV3 T2.scale T1.trans), T1.scale * T2.scale⟩ := rfl
theorem adj_inv_pose3_def (T : Pose3) :
    adjInvPose3 T = ⟨transposeM3 T.rot, negV3 (matVec3 (transposeM3 T.rot) T.trans), T.scale⟩ := rfl
theorem wrench_power_def (tw : Twist3) (wr : Wrench3) :
    wrenchPower tw wr = dot3 tw.omega wr.torque + dot3 tw.vel wr.force := rfl
theorem rotate_twist3_def (R : Mat3) (tw : Twist3) :
    rotateTwist3 R tw = ⟨matVec3 R tw.omega, matVec3 R tw.vel⟩ := rfl
theorem rotate_wrench3_def (R : Mat3) (wr : Wrench3) :
    rotateWrench3 R wr = ⟨matVec3 R wr.torque, matVec3 R wr.force⟩ := rfl
theorem screw_point_vel3_def (tw : Twist3) (pt : Vec3) :
    screwPointVel3 tw pt = addV3 (cross3 tw.omega pt) tw.vel := rfl

attribute [irreducible] idPose3 applyPose3 composePose3 adjInvPose3 wrenchPower rotateTwist3 rotateWrench3 screwPointVel3

/-- Sealed `SE(3)` membership predicate: `T.rot` is a valid `ScaledSO3` matrix at `T.scale`. -/
structure ValidPose3 (T : Pose3) : Prop where
  private mk ::
  rot_so3 : ScaledSO3 T.rot T.scale

theorem valid_pose3_intro {T : Pose3} (h : ScaledSO3 T.rot T.scale) : ValidPose3 T := ⟨h⟩
theorem valid_pose3_rot {T : Pose3} (h : ValidPose3 T) : ScaledSO3 T.rot T.scale := h.rot_so3

theorem valid_pose3_id : ValidPose3 idPose3 := by
  apply valid_pose3_intro
  rw [id_pose3_def]
  exact scaled_so3_id

theorem apply_id_pose3 (p : Vec3) : applyPose3 idPose3 p = p := by
  rw [apply_pose3_def, id_pose3_def, mat_vec3_id, add_zero_v3]

theorem valid_pose3_compose {T1 T2 : Pose3} (h1 : ValidPose3 T1) (h2 : ValidPose3 T2) :
    ValidPose3 (composePose3 T1 T2) := by
  apply valid_pose3_intro
  rw [compose_pose3_def]
  exact scaled_so3_mul (valid_pose3_rot h1) (valid_pose3_rot h2)

theorem apply_pose3_diff (T : Pose3) (p q : Vec3) :
    subV3 (applyPose3 T p) (applyPose3 T q) = matVec3 T.rot (subV3 p q) := by
  rw [apply_pose3_def, apply_pose3_def, add_v3_def, add_v3_def, sub_v3_def, sub_v3_def,
      mat_vec3_def, mat_vec3_def, mat_vec3_def]
  exact vec3_ext (by grind) (by grind) (by grind)

/-- `SE(3)` Rigid Isometry Theorem: every valid `SE(3)` rigid transformation preserves pairwise
    squared Euclidean distances (`distSq3 (T p) (T q) = s^2 * distSq3 p q`).
    Gold Pillar (`3/3` independent proofs). -/
theorem se3_preserves_dist_sq {T : Pose3} (hT : ValidPose3 T) (p q : Vec3) :
    distSq3 (applyPose3 T p) (applyPose3 T q) = (T.scale * T.scale) * distSq3 p q := by
  rw [dist_sq3_def, dist_sq3_def, apply_pose3_diff]
  exact scaled_so3_preserves_norm (valid_pose3_rot hT) (subV3 p q)

/-- Rigid body collinearity preservation: if `p, q, r` are collinear (`(q - p) × (r - p) = 0`) and we translate
    by `t`, collinearity is strictly invariant. -/
theorem translation_preserves_collinear (t p q r : Vec3)
    (hc : Collinear3 (subV3 q p) (subV3 r p)) :
    Collinear3 (subV3 (addV3 q t) (addV3 p t)) (subV3 (addV3 r t) (addV3 p t)) := by
  have hd1 : subV3 (addV3 q t) (addV3 p t) = subV3 q p := by
    rw [add_v3_def, add_v3_def, sub_v3_def, sub_v3_def]
    exact vec3_ext (by grind) (by grind) (by grind)
  have hd2 : subV3 (addV3 r t) (addV3 p t) = subV3 r p := by
    rw [add_v3_def, add_v3_def, sub_v3_def, sub_v3_def]
    exact vec3_ext (by grind) (by grind) (by grind)
  rw [hd1, hd2]
  exact hc

/-- Inverse Pose Recovery (Left): applying `adjInvPose3 T` after `T` recovers `scale^2 * p` exactly! -/
theorem adj_inv_pose3_left_cancel {T : Pose3} (hT : ValidPose3 T) (p : Vec3) :
    applyPose3 (adjInvPose3 T) (applyPose3 T p) = scaleV3 (T.scale * T.scale) p := by
  have ho := (valid_pose3_rot hT).orth_left
  rw [apply_pose3_def, apply_pose3_def, adj_inv_pose3_def]
  dsimp only
  rw [mat_vec3_add, ← mat_vec3_mul, ho]
  rw [scale_m3_def, id_m3_def, mat_vec3_def, neg_v3_def, add_v3_def, add_v3_def, scale_v3_def]
  exact vec3_ext (by grind) (by grind) (by grind)

/-- `SE(3)` Group Inverse Closure: `T ∈ ValidPose3 ⟹ adjInvPose3 T ∈ ValidPose3`. -/
theorem valid_pose3_adj_inv {T : Pose3} (hT : ValidPose3 T) : ValidPose3 (adjInvPose3 T) := by
  apply valid_pose3_intro
  rw [adj_inv_pose3_def]
  exact scaled_so3_transpose (valid_pose3_rot hT)

/-- Unit-Scale Inverse Pose Recovery (Right): when `T.scale = 1`, applying `T` after `adjInvPose3 T` recovers `p`. -/
theorem adj_inv_pose3_right_unit {T : Pose3} (hT : ValidPose3 T) (hs : T.scale = 1) (p : Vec3) :
    applyPose3 T (applyPose3 (adjInvPose3 T) p) = p := by
  have ho := scaled_so3_orth_right (valid_pose3_rot hT)
  rw [hs] at ho
  have hneg :
      matVec3 T.rot (negV3 (matVec3 (transposeM3 T.rot) T.trans)) =
        negV3 (matVec3 (mulM3 T.rot (transposeM3 T.rot)) T.trans) := by
    rw [neg_v3_def, mat_vec3_def, mat_vec3_def, mul_m3_def, mat_vec3_def, neg_v3_def]
    exact vec3_ext (by grind) (by grind) (by grind)
  rw [apply_pose3_def, apply_pose3_def, adj_inv_pose3_def]
  dsimp only
  rw [mat_vec3_add, ← mat_vec3_mul, hneg, ho]
  rw [scale_m3_def, id_m3_def, mat_vec3_def, mat_vec3_def, neg_v3_def, add_v3_def, add_v3_def]
  exact vec3_ext (by grind) (by grind) (by grind)

/-- Spatial Wrench-Twist Power Frame Invariance: mechanical power `ω · τ + v · f` is invariant
    (up to `s^2`) under any `SO(3)` change of reference frame! -/
theorem wrench_power_so3_invariant {R : Mat3} {s : Int}
    (hR : ScaledSO3 R s) (tw : Twist3) (wr : Wrench3) :
    wrenchPower (rotateTwist3 R tw) (rotateWrench3 R wr) = (s * s) * wrenchPower tw wr := by
  rw [wrench_power_def, wrench_power_def, rotate_twist3_def, rotate_wrench3_def]
  have h1 := scaled_so3_preserves_dot hR tw.omega wr.torque
  have h2 := scaled_so3_preserves_dot hR tw.vel wr.force
  show dot3 (matVec3 R tw.omega) (matVec3 R wr.torque) + dot3 (matVec3 R tw.vel) (matVec3 R wr.force) = _
  rw [h1, h2]
  grind

/--Rigid-body two-point velocity inextensibility: along any rigid velocity field `v(x) = ω × x + v₀`,
   the relative velocity `v(p) - v(q)` is orthogonal to the rod `p - q` (`(p - q) · (v(p) - v(q)) = 0`),
   reflecting `d/dt ‖p - q‖^2 = 0`! -/
theorem rigid_screw_rod_orthogonality (tw : Twist3) (p q : Vec3) :
    Orthogonal3 (subV3 p q) (subV3 (screwPointVel3 tw p) (screwPointVel3 tw q)) := by
  apply orthogonal3_intro
  rw [screw_point_vel3_def, screw_point_vel3_def, add_v3_def, add_v3_def,
      sub_v3_def, sub_v3_def, cross3_def, cross3_def, dot3_def]
  grind

end Tengai.Geometry
