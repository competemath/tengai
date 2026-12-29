import Tengai.Physics.Mechanics

namespace Tawatur.RotEnergyViaBinetQuat

open Tengai.Algebra
open Tengai.Geometry
open Tengai.Physics

theorem pure_quat_cross_norm (r omega : Vec3) :
    normSq3 (cross3 r omega) =
      normSqQ (mulQ (vecToQuat r) (vecToQuat omega)) - dot3 r omega * dot3 r omega := by
  rw [pure_quat_mul_eq_dot_cross r omega, norm_sq_q_def, norm_sq3_def]
  grind

theorem pure_quat_prod_norm (r omega : Vec3) :
    normSqQ (mulQ (vecToQuat r) (vecToQuat omega)) = normSq3 r * normSq3 omega := by
  rw [norm_sq_mul_q, vec_to_quat_def, vec_to_quat_def,
      norm_sq_q_def, norm_sq_q_def, norm_sq3_def, norm_sq3_def]
  grind

theorem pt_rot_energy_lagrange (m : Int) (r omega : Vec3) :
    ptRotEnergyQuad m r omega = m * (normSq3 r * normSq3 omega - dot3 r omega * dot3 r omega) := by
  rw [pt_rot_energy_quad_def, pure_quat_cross_norm, pure_quat_prod_norm]

end Tawatur.RotEnergyViaBinetQuat
