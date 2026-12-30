import Tengai.Robotics.DexterousTooling

namespace Tawatur.TissueMat3DiagVirtualWork

open Tengai.Bounds
open Tengai.Geometry
open Tengai.Robotics

theorem tissue_rayleigh_sandwich {K : TissueStiffness3} {kMin kMax : Int}
    (hK : ValidTissue3 K kMin kMax) (disp : Vec3) :
    kMin * normSq3 disp ≤ twiceStrainEnergy3 K disp ∧
      twiceStrainEnergy3 K disp ≤ kMax * normSq3 disp := by
  let MK : Mat3 := ⟨⟨K.kx, 0, 0⟩, ⟨0, K.ky, 0⟩, ⟨0, 0, K.kz⟩⟩
  let Mlo : Mat3 := subM3 MK (scaleM3 kMin idM3)
  let Mhi : Mat3 := subM3 (scaleM3 kMax idM3) MK
  have hforce : palpationForce3 K disp = matVec3 MK disp := by
    dsimp only [MK]
    rw [palpation_force3_def, mat_vec3_def]
    exact vec3_ext (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
  have hlo_vec : subV3 (palpationForce3 K disp) (scaleV3 kMin disp) = matVec3 Mlo disp := by
    rw [hforce]
    dsimp only [Mlo, MK]
    rw [sub_m3_def, scale_m3_def, id_m3_def,
        mat_vec3_def, mat_vec3_def, sub_v3_def, scale_v3_def]
    exact vec3_ext (by dsimp only; grind) (by dsimp only; grind) (by dsimp only; grind)
  have hhi_vec : subV3 (scaleV3 kMax disp) (palpationForce3 K disp) = matVec3 Mhi disp := by
    rw [hforce]
    dsimp only [Mhi, MK]
    rw [sub_m3_def, scale_m3_def, id_m3_def,
        mat_vec3_def, mat_vec3_def, sub_v3_def, scale_v3_def]
    exact vec3_ext (by dsimp only; grind) (by dsimp only; grind) (by dsimp only; grind)
  have hvw := palpation_virtual_work_eq_twice_strain K disp
  have h1 :
      twiceStrainEnergy3 K disp - kMin * normSq3 disp =
        dot3 disp (matVec3 Mlo disp) := by
    rw [← hvw, ← dot3_self_eq_norm_sq3 disp, ← dot3_scale_right kMin disp disp,
        dot3_comm (palpationForce3 K disp) disp, ← dot3_sub_right, hlo_vec]
  have h2 :
      kMax * normSq3 disp - twiceStrainEnergy3 K disp =
        dot3 disp (matVec3 Mhi disp) := by
    rw [← hvw, ← dot3_self_eq_norm_sq3 disp, ← dot3_scale_right kMax disp disp,
        dot3_comm (palpationForce3 K disp) disp, ← dot3_sub_right, hhi_vec]
  have h1_breg :
      dot3 disp (matVec3 Mlo disp) =
        (K.kx - kMin) * bregmanSq disp.x 0 +
          (K.ky - kMin) * bregmanSq disp.y 0 +
          (K.kz - kMin) * bregmanSq disp.z 0 := by
    dsimp only [Mlo, MK]
    rw [sub_m3_def, scale_m3_def, id_m3_def, mat_vec3_def, dot3_def,
        bregman_sq_def, bregman_sq_def, bregman_sq_def]
    dsimp only
    grind
  have h2_breg :
      dot3 disp (matVec3 Mhi disp) =
        (kMax - K.kx) * bregmanSq disp.x 0 +
          (kMax - K.ky) * bregmanSq disp.y 0 +
          (kMax - K.kz) * bregmanSq disp.z 0 := by
    dsimp only [Mhi, MK]
    rw [sub_m3_def, scale_m3_def, id_m3_def, mat_vec3_def, dot3_def,
        bregman_sq_def, bregman_sq_def, bregman_sq_def]
    dsimp only
    grind
  have bx : 0 ≤ bregmanSq disp.x 0 := bregman_sq_nonneg disp.x 0
  have by_ : 0 ≤ bregmanSq disp.y 0 := bregman_sq_nonneg disp.y 0
  have bz : 0 ≤ bregmanSq disp.z 0 := bregman_sq_nonneg disp.z 0
  have l1 := Int.mul_nonneg (by have := hK.kx_lo; omega : 0 ≤ K.kx - kMin) bx
  have l2 := Int.mul_nonneg (by have := hK.ky_lo; omega : 0 ≤ K.ky - kMin) by_
  have l3 := Int.mul_nonneg (by have := hK.kz_lo; omega : 0 ≤ K.kz - kMin) bz
  have u1 := Int.mul_nonneg (by have := hK.kx_hi; omega : 0 ≤ kMax - K.kx) bx
  have u2 := Int.mul_nonneg (by have := hK.ky_hi; omega : 0 ≤ kMax - K.ky) by_
  have u3 := Int.mul_nonneg (by have := hK.kz_hi; omega : 0 ≤ kMax - K.kz) bz
  exact ⟨by omega, by omega⟩

end Tawatur.TissueMat3DiagVirtualWork
