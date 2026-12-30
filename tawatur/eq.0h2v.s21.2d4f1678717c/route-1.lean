import Tengai.Robotics.SurgicalRCM
import Tengai.Algebra.Matrices2

namespace Tawatur.WristManipMat2GramDet

open Tengai.Algebra
open Tengai.Geometry
open Tengai.Robotics

def gramMat2 (a1 a2 : Vec3) : Mat2 :=
  ⟨dot3 a1 a1, dot3 a1 a2, dot3 a2 a1, dot3 a2 a2⟩

theorem gram_mat2_symmetric (a1 a2 : Vec3) :
    transposeM2 (gramMat2 a1 a2) = gramMat2 a1 a2 := by
  dsimp [gramMat2]
  rw [transpose_m2_def, dot3_comm a2 a1]

theorem wrist_eq_det2_gram (a1 a2 : Vec3) :
    wristManipGram a1 a2 = det2 (gramMat2 a1 a2) := by
  have hs := gram_mat2_symmetric a1 a2
  dsimp [gramMat2]
  rw [wrist_manip_gram_def, det2_def, dot3_self_eq_norm_sq3 a1, dot3_self_eq_norm_sq3 a2,
      dot3_comm a2 a1]

theorem det2_gram_eq_binet (a1 a2 : Vec3) :
    det2 (gramMat2 a1 a2) = normSq3 (cross3 a1 a2) := by
  dsimp [gramMat2]
  rw [det2_def, ← binet_cauchy_three a1 a2 a1 a2, dot3_self_eq_norm_sq3 (cross3 a1 a2)]

theorem wrist_manipulability_eq_cross_sq (axis1 axis2 : Vec3) :
    wristManipGram axis1 axis2 = normSq3 (cross3 axis1 axis2) := by
  rw [wrist_eq_det2_gram, det2_gram_eq_binet]

end Tawatur.WristManipMat2GramDet
