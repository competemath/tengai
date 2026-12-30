import Tengai.Physics.Relativity
import Tengai.Bounds.ConvexOptimization

namespace Tawatur.LorentzIntervalViaInner

open Tengai.Bounds
open Tengai.Physics

theorem minkowski_sq_eq_inner_self (u : Event4) :
    minkowskiSq u = minkowskiInner u u := by
  have hb : bregmanSq (minkowskiSq u) (minkowskiInner u u) = 0 := by
    rw [minkowski_sq_def, minkowski_inner_def, bregman_sq_def]
    grind
  exact (bregman_sq_zero_iff _ _).mp hb

theorem lorentz_boost_preserves_interval {g bg s : Int}
    (hl : ScaledLorentzParams g bg s) (e : Event4) :
    minkowskiSq (lorentzBoostX g bg s e) = (s * s) * minkowskiSq e := by
  rw [minkowski_sq_eq_inner_self (lorentzBoostX g bg s e),
      minkowski_sq_eq_inner_self e]
  exact lorentz_boost_preserves_inner hl e e

end Tawatur.LorentzIntervalViaInner
