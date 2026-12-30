import Tengai.Physics.ElectromagnetismWaves
import Tengai.Bounds.ConvexOptimization

namespace Tawatur.LorentzIntervalViaDopplerNull

open Tengai.Bounds
open Tengai.Geometry
open Tengai.Physics

theorem minkowski_as_null_minus_bregman (u : Event4) :
    minkowskiSq u = (u.ct - u.x) * (u.ct + u.x) - normSq3 ⟨0, u.y, u.z⟩ := by
  rw [minkowski_sq_def, norm_sq3_def]
  grind

theorem boost_transverse_norm_scale (g bg s : Int) (e : Event4) :
    normSq3 ⟨0, (lorentzBoostX g bg s e).y, (lorentzBoostX g bg s e).z⟩ =
      (s * s) * normSq3 ⟨0, e.y, e.z⟩ := by
  have hs := norm_sq3_scale s ⟨0, e.y, e.z⟩
  rw [lorentz_boost_x_def, scale_v3_def] at *
  dsimp only at *
  have hz : s * 0 = 0 := by omega
  rw [hz] at hs
  exact hs

theorem lorentz_boost_preserves_interval {g bg s : Int}
    (hl : ScaledLorentzParams g bg s) (e : Event4) :
    minkowskiSq (lorentzBoostX g bg s e) = (s * s) * minkowskiSq e := by
  have hb : bregmanSq (minkowskiSq (lorentzBoostX g bg s e)) ((s * s) * minkowskiSq e) = 0 := by
    rw [minkowski_as_null_minus_bregman (lorentzBoostX g bg s e),
        minkowski_as_null_minus_bregman e,
        doppler_null_product_invariance hl e,
        boost_transverse_norm_scale g bg s e,
        bregman_sq_def]
    grind
  exact (bregman_sq_zero_iff _ _).mp hb

end Tawatur.LorentzIntervalViaDopplerNull
