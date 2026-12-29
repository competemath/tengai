import Tengai.Physics.ElectromagnetismWaves
import Tengai.Bounds.ConvexOptimization

namespace Tawatur.EMPoyntingLagrangeBregman

open Tengai.Bounds
open Tengai.Geometry
open Tengai.Physics

theorem poynting_le_prod_norms (F : EMField) :
    normSq3 (poyntingVec F) ≤ normSq3 F.elec * normSq3 F.mag := by
  rw [poynting_vec_def]
  have hl := lagrange_vec3 F.elec F.mag
  have hd := bregman_sq_nonneg (dot3 F.elec F.mag) 0
  rw [bregman_sq_def] at hd
  have he : (dot3 F.elec F.mag - 0) * (dot3 F.elec F.mag - 0) =
      dot3 F.elec F.mag * dot3 F.elec F.mag := by grind
  omega

theorem four_prod_le_sq_sum_bregman (a b : Int) :
    4 * (a * b) ≤ (a + b) * (a + b) := by
  have hb := bregman_sq_nonneg a b
  rw [bregman_sq_def] at hb
  have hexp : (a + b) * (a + b) - 4 * (a * b) = (a - b) * (a - b) := by grind
  omega

theorem em_poynting_sq_le_energy_sq (F : EMField) :
    4 * normSq3 (poyntingVec F) ≤ emTwiceEnergy F * emTwiceEnergy F := by
  have h1 := poynting_le_prod_norms F
  have h2 := four_prod_le_sq_sum_bregman (normSq3 F.elec) (normSq3 F.mag)
  rw [em_twice_energy_def]
  omega

end Tawatur.EMPoyntingLagrangeBregman
