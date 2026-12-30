import Tengai.Geometry.Vec3

namespace Tawatur.JacobiViaBacCab

open Tengai.Geometry

theorem cyclic_sub_scale_norm_zero (a b c : Vec3) (ab bc ca : Int) :
    normSq3 (addV3 (addV3 (subV3 (scaleV3 ca b) (scaleV3 ab c))
                          (subV3 (scaleV3 ab c) (scaleV3 bc a)))
                   (subV3 (scaleV3 bc a) (scaleV3 ca b))) = 0 := by
  rw [sub_v3_def, sub_v3_def, sub_v3_def, scale_v3_def, scale_v3_def, scale_v3_def,
      add_v3_def, add_v3_def, norm_sq3_def]
  grind

theorem jacobi_cross3 (u v w : Vec3) :
    addV3 (addV3 (cross3 u (cross3 v w)) (cross3 v (cross3 w u))) (cross3 w (cross3 u v)) = zeroV3 := by
  rw [bac_cab_three u v w, bac_cab_three v w u, bac_cab_three w u v,
      dot3_comm v u, dot3_comm w v, dot3_comm w u]
  exact (norm_sq3_zero_iff _).mp (cyclic_sub_scale_norm_zero u v w (dot3 u v) (dot3 v w) (dot3 u w))

end Tawatur.JacobiViaBacCab
