import Tengai.Robotics.DexterousTooling

namespace Tawatur.SkewShaftLagrangeCross

open Tengai.Geometry
open Tengai.Robotics

theorem skew_shaft_min_dist_bound (p1 p2 d1 d2 : Vec3) (lam1 lam2 : Int) :
    skewSepProj p1 p2 d1 d2 * skewSepProj p1 p2 d1 d2 ≤
      normSq3 (cross3 d1 d2) *
        distSq3 (rcmShaftPoint p1 d1 lam1) (rcmShaftPoint p2 d2 lam2) := by
  let delta : Vec3 := subV3 (rcmShaftPoint p1 d1 lam1) (rcmShaftPoint p2 d2 lam2)
  let n : Vec3 := cross3 d1 d2
  have hl := lagrange_vec3 delta n
  have hnn := norm_sq3_nonneg (cross3 delta n)
  have ho1 := orthogonal3_spec (dot3_cross_orth_left d1 d2)
  have ho2 := orthogonal3_spec (dot3_cross_orth_right d1 d2)
  have hproj : dot3 delta n = -skewSepProj p1 p2 d1 d2 := by
    dsimp only [delta, n]
    rw [skew_sep_proj_def, rcm_shaft_point_def, rcm_shaft_point_def]
    rw [add_v3_def, add_v3_def, scale_v3_def, scale_v3_def, sub_v3_def, sub_v3_def]
    rw [dot3_def] at ho1 ho2 ⊢
    rw [dot3_def]
    dsimp only at ho1 ho2 ⊢
    grind
  rw [hproj] at hl
  have hsq : (-skewSepProj p1 p2 d1 d2) * (-skewSepProj p1 p2 d1 d2) =
      skewSepProj p1 p2 d1 d2 * skewSepProj p1 p2 d1 d2 := by grind
  rw [hsq] at hl
  rw [dist_sq3_def]
  change skewSepProj p1 p2 d1 d2 * skewSepProj p1 p2 d1 d2 ≤ normSq3 n * normSq3 delta
  have hcomm : normSq3 delta * normSq3 n = normSq3 n * normSq3 delta := by grind
  omega

end Tawatur.SkewShaftLagrangeCross
