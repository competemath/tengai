import Tengai.Physics.QuantumThermodynamics
import Tengai.Bounds.ConvexOptimization

namespace Tawatur.SchnakenbergState2Bregman

open Tengai.Bounds
open Tengai.Physics

theorem schnakenberg_entropy_production_nonneg {pi1 pi2 w12 w21 : Int}
    (hdb : DetailedBalance2 pi1 pi2 w12 w21) (p1 p2 : Int) :
    0 ≤ entropyProdProxy2 p1 p2 pi1 pi2 w12 w21 := by
  have hsym := detailed_balance2_symm hdb
  have hid2 :
      pi2 * entropyProdProxy2 p1 p2 pi1 pi2 w12 w21 =
        w12 * bregmanSq (p1 * pi2) (p2 * pi1) := by
    rw [entropy_prod_proxy2_def, markov_flux2_def, thermodynamic_affinity2_def, bregman_sq_def]
    have hb := hsym.balance
    grind
  have hnn : 0 ≤ w12 * bregmanSq (p1 * pi2) (p2 * pi1) :=
    Int.mul_nonneg hdb.w12_nonneg (bregman_sq_nonneg (p1 * pi2) (p2 * pi1))
  have hp2 : 0 < pi2 := hdb.pi2_pos
  by_cases hneg : entropyProdProxy2 p1 p2 pi1 pi2 w12 w21 < 0
  · have hlt := Int.mul_lt_mul_of_pos_left hneg hp2
    omega
  · omega

end Tawatur.SchnakenbergState2Bregman
