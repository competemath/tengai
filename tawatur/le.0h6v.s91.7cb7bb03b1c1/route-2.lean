import Tengai.Robotics.DexterousTooling
import Tengai.Algebra.Quaternions

namespace Tawatur.SkewShaftQuatNorm

open Tengai.Algebra
open Tengai.Bounds
open Tengai.Geometry
open Tengai.Robotics

theorem skew_shaft_min_dist_bound (p1 p2 d1 d2 : Vec3) (lam1 lam2 : Int) :
    skewSepProj p1 p2 d1 d2 * skewSepProj p1 p2 d1 d2 ≤
      normSq3 (cross3 d1 d2) *
        distSq3 (rcmShaftPoint p1 d1 lam1) (rcmShaftPoint p2 d2 lam2) := by
  let s1 : Vec3 := rcmShaftPoint p1 d1 lam1
  let s2 : Vec3 := rcmShaftPoint p2 d2 lam2
  let v : Vec3 := subV3 s2 s1
  let u : Vec3 := cross3 d1 d2
  have hinv : dot3 v u = skewSepProj p1 p2 d1 d2 :=
    skew_sep_proj_depth_invariant p1 p2 d1 d2 lam1 lam2
  have hmul := norm_sq_mul_q (vecToQuat v) (vecToQuat u)
  rw [pure_quat_mul_eq_dot_cross v u, hinv] at hmul
  have hu : normSqQ (vecToQuat u) = normSq3 u := by
    rw [vec_to_quat_def, norm_sq_q_def, norm_sq3_def]
    dsimp only
    omega
  have hv_conj : conjQ (vecToQuat (subV3 s1 s2)) = vecToQuat v := by
    dsimp only [v]
    rw [vec_to_quat_def, vec_to_quat_def, conj_q_def, sub_v3_def, sub_v3_def]
    exact quat_ext rfl (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
  have hv : normSqQ (vecToQuat v) = distSq3 s1 s2 := by
    rw [← hv_conj, norm_sq_conj_q, vec_to_quat_def, norm_sq_q_def, dist_sq3_def, norm_sq3_def]
    dsimp only
    omega
  rw [hv, hu] at hmul
  have hrem :
      normSqQ ⟨-(skewSepProj p1 p2 d1 d2), (cross3 v u).x, (cross3 v u).y, (cross3 v u).z⟩ -
        skewSepProj p1 p2 d1 d2 * skewSepProj p1 p2 d1 d2 =
        bregmanSq (cross3 v u).x 0 + bregmanSq (cross3 v u).y 0 + bregmanSq (cross3 v u).z 0 := by
    rw [norm_sq_q_def, bregman_sq_def, bregman_sq_def, bregman_sq_def]
    dsimp only
    grind
  have bx := bregman_sq_nonneg (cross3 v u).x 0
  have by_ := bregman_sq_nonneg (cross3 v u).y 0
  have bz := bregman_sq_nonneg (cross3 v u).z 0
  have hcomm : distSq3 s1 s2 * normSq3 u = normSq3 u * distSq3 s1 s2 := by grind
  have hineq : skewSepProj p1 p2 d1 d2 * skewSepProj p1 p2 d1 d2 ≤ normSq3 u * distSq3 s1 s2 := by
    omega
  exact hineq

end Tawatur.SkewShaftQuatNorm
