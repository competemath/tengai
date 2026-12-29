import Tengai.Physics.ElectromagnetismWaves
import Tengai.Bounds.ConvexOptimization

namespace Tawatur.TwoPhotonDirectBregman

open Tengai.Bounds
open Tengai.Physics

theorem sum_sq_via_bregman3 (a b : Int) :
    (a + b) * (a + b) = a * a + b * b + 2 * (a * b) := by
  have h3 := bregman_sq_three_point a 0 (-b)
  rw [bregman_sq_def, bregman_sq_def, bregman_sq_def] at h3
  grind

theorem expand_minkowski_via_bregman (p1 p2 : Event4) :
    minkowskiSq (addE4 p1 p2) =
      minkowskiSq p1 + minkowskiSq p2 + 2 * minkowskiInner p1 p2 := by
  rw [add_e4_def, minkowski_sq_def, minkowski_sq_def, minkowski_sq_def, minkowski_inner_def]
  dsimp only
  rw [sum_sq_via_bregman3 p1.ct p2.ct, sum_sq_via_bregman3 p1.x p2.x,
      sum_sq_via_bregman3 p1.y p2.y, sum_sq_via_bregman3 p1.z p2.z]
  grind

theorem two_photon_invariant_mass {p1 p2 : Event4}
    (h1 : Nullcone p1) (h2 : Nullcone p2) :
    minkowskiSq (addE4 p1 p2) = 2 * minkowskiInner p1 p2 := by
  rw [expand_minkowski_via_bregman, nullcone_spec h1, nullcone_spec h2]
  omega

end Tawatur.TwoPhotonDirectBregman
