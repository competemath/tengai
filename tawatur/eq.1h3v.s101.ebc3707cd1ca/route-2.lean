import Tengai.Physics.QuantumThermodynamics
import Tengai.Bounds.KalmanMPC

namespace Tawatur.BlochMinkowskiLightcone

open Tengai.Algebra
open Tengai.Bounds
open Tengai.Geometry
open Tengai.Physics

theorem bloch_unitary_purity_conserved {q : Quat} (hq : 0 < normSqQ q) (r : Vec3) (rad : Int) :
    blochPurityDeficit (matVec3 (quatToMat3 q) r) (normSqQ q * rad) =
      (normSqQ q * normSqQ q) * blochPurityDeficit r rad := by
  have _ : normSqQ q ≠ 0 := Int.ne_of_gt hq
  let ev : Event4 := ⟨rad, r.x, r.y, r.z⟩
  have heta : (⟨r.x, r.y, r.z⟩ : Vec3) = r := by cases r; rfl
  have h1 : blochPurityDeficit r rad = minkowskiSq ev := by
    dsimp only [ev]
    rw [bloch_purity_deficit_def, minkowski_sq_def, norm_sq3_def]
    dsimp only
    omega
  have h2 :
      blochPurityDeficit (matVec3 (quatToMat3 q) r) (normSqQ q * rad) =
        minkowskiSq (rotateEvent4 (quatToMat3 q) (normSqQ q) ev) := by
    dsimp only [ev]
    rw [rotate_event4_def]
    dsimp only
    rw [heta, bloch_purity_deficit_def, minkowski_sq_def, norm_sq3_def]
    dsimp only
    omega
  rw [h1, h2]
  have hb0 :
      fenchelQuadGap 1 1 1
        (minkowskiSq (rotateEvent4 (quatToMat3 q) (normSqQ q) ev))
        ((normSqQ q * normSqQ q) * minkowskiSq ev) = 0 := by
    dsimp only [ev]
    rw [fenchel_quad_gap_diag, rotate_event4_def, minkowski_sq_def, minkowski_sq_def,
        quat_to_mat3_def, mat_vec3_def, norm_sq_q_def]
    dsimp only
    grind
  have hb_eq :
      bregmanSq
        (minkowskiSq (rotateEvent4 (quatToMat3 q) (normSqQ q) ev))
        ((normSqQ q * normSqQ q) * minkowskiSq ev) = 0 := by
    rw [fenchel_quad_gap_diag] at hb0
    rw [bregman_sq_def]
    omega
  exact (bregman_sq_zero_iff _ _).mp hb_eq

end Tawatur.BlochMinkowskiLightcone
