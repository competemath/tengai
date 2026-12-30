import Tengai.Bounds.KalmanMPC
import Tengai.Algebra.Gaussian

namespace Tawatur.KalmanNaiveBridgeNatAbs

open Tengai.Algebra
open Tengai.Bounds

theorem joseph_kalman_optimal_min (k h : Int) {p r : Int} (hp : 0 ≤ p) (hr : 0 ≤ r) :
    josephCov1D (kalmanInnovVar1D h p r) (h * p) h p r ≤
      josephCov1D (kalmanInnovVar1D h p r) k h p r := by
  rw [joseph_eq_naive_at_optimal]
  have hexp :
      josephCov1D (kalmanInnovVar1D h p r) k h p r -
        naiveKalmanCov1D (kalmanInnovVar1D h p r) (h * p) h p =
        ((((h.natAbs * h.natAbs : Nat) : Int) * p + r) *
          ((((k - h * p).natAbs * (k - h * p).natAbs : Nat) : Int))) := by
    rw [nat_abs_sq_eq h, nat_abs_sq_eq (k - h * p),
        joseph_cov1d_def, naive_kalman_cov1d_def, kalman_innov_var1d_def]
    grind
  have hn1 : 0 ≤ ((h.natAbs * h.natAbs : Nat) : Int) := Int.natCast_nonneg _
  have hn2 : 0 ≤ (((k - h * p).natAbs * (k - h * p).natAbs : Nat) : Int) := Int.natCast_nonneg _
  have hs : 0 ≤ ((h.natAbs * h.natAbs : Nat) : Int) * p + r := by
    have hm := Int.mul_nonneg hn1 hp
    omega
  have hprod := Int.mul_nonneg hs hn2
  omega

end Tawatur.KalmanNaiveBridgeNatAbs
