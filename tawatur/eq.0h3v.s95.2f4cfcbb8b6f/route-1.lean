import Tengai.Physics.Mechanics
import Tengai.Robotics.SurgicalRCM
import Tengai.Bounds.ConvexOptimization

namespace Tawatur.RotEnergyViaWristGram

open Tengai.Bounds
open Tengai.Geometry
open Tengai.Robotics
open Tengai.Physics

theorem cross_r_omega_eq_wrist (r omega : Vec3) :
    bregmanSq (normSq3 (cross3 r omega)) (wristManipGram r omega) = 0 := by
  rw [← wrist_manipulability_eq_cross_sq r omega, bregman_sq_self]

theorem pt_rot_energy_lagrange (m : Int) (r omega : Vec3) :
    ptRotEnergyQuad m r omega = m * (normSq3 r * normSq3 omega - dot3 r omega * dot3 r omega) := by
  have hw := (bregman_sq_zero_iff _ _).mp (cross_r_omega_eq_wrist r omega)
  rw [pt_rot_energy_quad_def, hw, wrist_manip_gram_def]

end Tawatur.RotEnergyViaWristGram
