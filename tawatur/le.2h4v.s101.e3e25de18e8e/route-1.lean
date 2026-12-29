import Tengai.Bounds.KalmanMPC

namespace Tawatur.KalmanBregman

open Tengai.Bounds

theorem joseph_kalman_optimal_min (k h : Int) {p r : Int} (hp : 0 ≤ p) (hr : 0 ≤ r) :
    josephCov1D (kalmanInnovVar1D h p r) (h * p) h p r ≤
      josephCov1D (kalmanInnovVar1D h p r) k h p r := by
  have hdiff :
      josephCov1D (kalmanInnovVar1D h p r) k h p r -
        josephCov1D (kalmanInnovVar1D h p r) (h * p) h p r =
        (bregmanSq h 0 * p + r) * bregmanSq k (h * p) := by
    rw [joseph_cov1d_def, joseph_cov1d_def, kalman_innov_var1d_def, bregman_sq_def, bregman_sq_def]
    grind
  have hb1 : 0 ≤ bregmanSq h 0 := bregman_sq_nonneg h 0
  have hb2 : 0 ≤ bregmanSq k (h * p) := bregman_sq_nonneg k (h * p)
  have hs : 0 ≤ bregmanSq h 0 * p + r := by
    have hp1 : 0 ≤ bregmanSq h 0 * p := Int.mul_nonneg hb1 hp
    omega
  have hprod : 0 ≤ (bregmanSq h 0 * p + r) * bregmanSq k (h * p) := Int.mul_nonneg hs hb2
  omega

end Tawatur.KalmanBregman
