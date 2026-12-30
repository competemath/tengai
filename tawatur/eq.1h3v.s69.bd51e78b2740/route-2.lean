import Tengai.Geometry.RigidSE3
import Tengai.Physics.Relativity
import Tengai.Bounds.ConvexOptimization

namespace Tawatur.SE3DistViaMinkowskiSpatial

open Tengai.Bounds
open Tengai.Geometry
open Tengai.Physics

def spatialEvent (v : Vec3) : Event4 := ⟨0, v.x, v.y, v.z⟩

theorem minkowski_spatial_eq_neg_norm (v : Vec3) :
    minkowskiSq (spatialEvent v) = -normSq3 v := by
  dsimp [spatialEvent]
  rw [minkowski_sq_def, norm_sq3_def]
  grind

theorem rotate_spatial_eq (R : Mat3) (s : Int) (v : Vec3) :
    rotateEvent4 R s (spatialEvent v) = spatialEvent (matVec3 R v) := by
  dsimp [spatialEvent]
  rw [rotate_event4_def]
  dsimp only
  have hz : s * 0 = 0 := by omega
  rw [hz]

theorem bregman_shift_pose_diff (T : Pose3) (p q : Vec3) :
    bregmanSq (distSq3 (applyPose3 T p) (applyPose3 T q))
      (normSq3 (matVec3 T.rot (subV3 p q))) = 0 := by
  rw [dist_sq3_def, apply_pose3_def, apply_pose3_def, add_v3_def, add_v3_def,
      sub_v3_def, sub_v3_def, mat_vec3_def, mat_vec3_def, mat_vec3_def,
      norm_sq3_def, norm_sq3_def, bregman_sq_def]
  grind

theorem se3_preserves_dist_sq {T : Pose3} (hT : ValidPose3 T) (p q : Vec3) :
    distSq3 (applyPose3 T p) (applyPose3 T q) = (T.scale * T.scale) * distSq3 p q := by
  have hb := (bregman_sq_zero_iff _ _).mp (bregman_shift_pose_diff T p q)
  have hm := so3_rotation_preserves_minkowski hT.rot_so3 (spatialEvent (subV3 p q))
  rw [rotate_spatial_eq, minkowski_spatial_eq_neg_norm, minkowski_spatial_eq_neg_norm] at hm
  rw [hb, dist_sq3_def]
  grind

end Tawatur.SE3DistViaMinkowskiSpatial
