import Tengai.Physics.QuantumThermodynamics
import Tengai.Algebra.Matrices2
import Tengai.Bounds.KalmanMPC

namespace Tawatur.SchnakenbergMat2Fenchel

open Tengai.Algebra
open Tengai.Bounds
open Tengai.Physics

theorem schnakenberg_entropy_production_nonneg {pi1 pi2 w12 w21 : Int}
    (hdb : DetailedBalance2 pi1 pi2 w12 w21) (p1 p2 : Int) :
    0 ≤ entropyProdProxy2 p1 p2 pi1 pi2 w12 w21 := by
  let M : Mat2 := ⟨p1, p2, pi1, pi2⟩
  let B : Mat2 := ⟨pi1, pi2, w21, w12⟩
  have hB0 : det2 (transposeM2 B) = 0 := by
    dsimp only [B]
    rw [transpose_m2_def, det2_def]
    dsimp only
    have hb := hdb.balance
    grind
  have hp1_sq : 0 < pi1 * pi1 := Int.mul_pos hdb.pi1_pos hdb.pi1_pos
  have hk_nn : 0 ≤ pi1 * w21 :=
    Int.mul_nonneg (Int.le_of_lt hdb.pi1_pos) hdb.w21_nonneg
  have hdisc : (pi1 * w21) * (pi1 * w21) ≤ (pi1 * w21) * (pi1 * w21) := by omega
  have hfg_nn : 0 ≤ fenchelQuadGap (pi1 * w21) (pi1 * w21) (pi1 * w21) (det2 M) 0 :=
    fenchel_quad_gap_nonneg hk_nn hk_nn hdisc (det2 M) 0
  have hflux : pi1 * markovFlux2 p1 p2 w12 w21 = w21 * det2 M + w21 * det2 (transposeM2 B) - w21 * det2 (transposeM2 B) := by
    rw [hB0]
    dsimp only [M]
    rw [markov_flux2_def, det2_def]
    dsimp only
    have hb := hdb.balance
    grind
  have haff : thermodynamicAffinity2 p1 p2 pi1 pi2 = det2 M := by
    dsimp only [M]
    rw [thermodynamic_affinity2_def, det2_def]
  have hsym :
      (pi1 * pi1) * entropyProdProxy2 p1 p2 pi1 pi2 w12 w21 =
        fenchelQuadGap (pi1 * w21) (pi1 * w21) (pi1 * w21) (det2 M) 0 := by
    rw [entropy_prod_proxy2_def, haff, fenchel_quad_gap_diag]
    calc
      (pi1 * pi1) * (markovFlux2 p1 p2 w12 w21 * det2 M)
        = pi1 * ((pi1 * markovFlux2 p1 p2 w12 w21) * det2 M) := by grind
      _ = pi1 * ((w21 * det2 M + w21 * det2 (transposeM2 B) - w21 * det2 (transposeM2 B)) * det2 M) := by rw [hflux]
      _ = (pi1 * w21) * ((det2 M - 0) * (det2 M - 0)) := by grind
  by_cases hneg : entropyProdProxy2 p1 p2 pi1 pi2 w12 w21 < 0
  · have hlt := Int.mul_lt_mul_of_pos_left hneg hp1_sq
    omega
  · omega

end Tawatur.SchnakenbergMat2Fenchel
