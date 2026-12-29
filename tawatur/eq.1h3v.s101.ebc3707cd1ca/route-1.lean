import Tengai.Physics.QuantumThermodynamics

namespace Tawatur.BlochQuatSandwich

open Tengai.Algebra
open Tengai.Geometry
open Tengai.Physics

theorem bloch_unitary_purity_conserved {q : Quat} (hq : 0 < normSqQ q) (r : Vec3) (rad : Int) :
    blochPurityDeficit (matVec3 (quatToMat3 q) r) (normSqQ q * rad) =
      (normSqQ q * normSqQ q) * blochPurityDeficit r rad := by
  have _ : 0 ≠ normSqQ q := Int.ne_of_lt hq
  let qr : Quat := vecToQuat r
  let rotQ : Quat := mulQ (mulQ q qr) (conjQ q)
  have hsand : rotQ = vecToQuat (matVec3 (quatToMat3 q) r) := by
    dsimp only [rotQ, qr]
    rw [vec_to_quat_def, vec_to_quat_def, quat_to_mat3_def, mat_vec3_def,
        conj_q_def, mul_q_def, mul_q_def]
    exact quat_ext (by grind) (by grind) (by grind) (by grind)
  have hqr : normSqQ qr = normSq3 r := by
    dsimp only [qr]
    rw [vec_to_quat_def, norm_sq_q_def, norm_sq3_def]
    dsimp only
    omega
  have hnorm : normSqQ rotQ = (normSqQ q * normSqQ q) * normSq3 r := by
    dsimp only [rotQ]
    rw [norm_sq_mul_q, norm_sq_mul_q, norm_sq_conj_q, hqr]
    grind
  have hvec : normSqQ (vecToQuat (matVec3 (quatToMat3 q) r)) = normSq3 (matVec3 (quatToMat3 q) r) := by
    rw [vec_to_quat_def, norm_sq_q_def, norm_sq3_def]
    dsimp only
    omega
  rw [hsand, hvec] at hnorm
  rw [bloch_purity_deficit_def, bloch_purity_deficit_def, hnorm]
  grind

end Tawatur.BlochQuatSandwich
