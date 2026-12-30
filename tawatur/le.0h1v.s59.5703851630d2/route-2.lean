import Tengai.Physics.ElectromagnetismWaves
import Tengai.Robotics.SurgicalRCM

namespace Tawatur.EMPoyntingHeavisideWrist

open Tengai.Bounds
open Tengai.Geometry
open Tengai.Robotics
open Tengai.Physics

theorem poynting_via_dual_wrist (F : EMField) :
    normSq3 (poyntingVec F) = wristManipGram F.mag (negV3 F.elec) := by
  have hd := heaviside_duality_preserves_energy_and_poynting F
  rw [← hd.2, em_dual_def, poynting_vec_def]
  dsimp only
  rw [← wrist_manipulability_eq_cross_sq]

theorem wrist_le_norm_prod (u v : Vec3) :
    wristManipGram u v ≤ normSq3 u * normSq3 v := by
  rw [wrist_manip_gram_def]
  have ham := two_mul_le_sq_add_sq (dot3 u v) 0
  have hsq : 0 ≤ dot3 u v * dot3 u v := by omega
  omega

theorem norm_neg_vec (v : Vec3) : normSq3 (negV3 v) = normSq3 v := by
  rw [neg_v3_def, norm_sq3_def, norm_sq3_def]
  grind

theorem em_poynting_sq_le_energy_sq (F : EMField) :
    4 * normSq3 (poyntingVec F) ≤ emTwiceEnergy F * emTwiceEnergy F := by
  rw [poynting_via_dual_wrist]
  have hw := wrist_le_norm_prod F.mag (negV3 F.elec)
  rw [norm_neg_vec] at hw
  have ham := two_mul_le_sq_add_sq (normSq3 F.elec) (normSq3 F.mag)
  rw [em_twice_energy_def]
  have hex : (normSq3 F.elec + normSq3 F.mag) * (normSq3 F.elec + normSq3 F.mag) =
      (normSq3 F.elec * normSq3 F.elec + normSq3 F.mag * normSq3 F.mag) +
        2 * (normSq3 F.elec * normSq3 F.mag) := by grind
  have hcomm : normSq3 F.mag * normSq3 F.elec = normSq3 F.elec * normSq3 F.mag := by grind
  omega

end Tawatur.EMPoyntingHeavisideWrist
