import Tengai.Physics.ElectromagnetismWaves

namespace Tawatur.TwoPhotonEnergyMomentum3D

open Tengai.Geometry
open Tengai.Physics

def mom3 (p : Event4) : Vec3 := ⟨p.x, p.y, p.z⟩

theorem nullcone_energy_eq_mom_sq {p : Event4} (h : Nullcone p) :
    p.ct * p.ct = normSq3 (mom3 p) := by
  have hs := nullcone_spec h
  dsimp [mom3]
  rw [minkowski_sq_def] at hs
  rw [norm_sq3_def]
  dsimp only
  omega

theorem add_e4_mom3 (p1 p2 : Event4) :
    mom3 (addE4 p1 p2) = addV3 (mom3 p1) (mom3 p2) := by
  dsimp [mom3]
  rw [add_e4_def, add_v3_def]

theorem minkowski_split_mom3 (p : Event4) :
    minkowskiSq p = p.ct * p.ct - normSq3 (mom3 p) := by
  dsimp [mom3]
  rw [minkowski_sq_def, norm_sq3_def]
  grind

theorem inner_split_mom3 (p1 p2 : Event4) :
    minkowskiInner p1 p2 = p1.ct * p2.ct - dot3 (mom3 p1) (mom3 p2) := by
  dsimp [mom3]
  rw [minkowski_inner_def, dot3_def]
  grind

theorem two_photon_invariant_mass {p1 p2 : Event4}
    (h1 : Nullcone p1) (h2 : Nullcone p2) :
    minkowskiSq (addE4 p1 p2) = 2 * minkowskiInner p1 p2 := by
  rw [minkowski_split_mom3, add_e4_mom3, norm_sq3_add_expand, inner_split_mom3]
  have e1 := nullcone_energy_eq_mom_sq h1
  have e2 := nullcone_energy_eq_mom_sq h2
  have hct : (addE4 p1 p2).ct = p1.ct + p2.ct := by rw [add_e4_def]
  rw [hct]
  grind

end Tawatur.TwoPhotonEnergyMomentum3D
