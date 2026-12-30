import Tengai.Robotics.DexterousTooling
import Tengai.Robotics.KinematicsPassivity
import Tengai.Bounds.KalmanMPC
import Tengai.Algebra.Quaternions

namespace Tawatur.TissueVirtualWallFenchel

open Tengai.Algebra
open Tengai.Bounds
open Tengai.Geometry
open Tengai.Robotics

theorem tissue_rayleigh_sandwich {K : TissueStiffness3} {kMin kMax : Int}
    (hK : ValidTissue3 K kMin kMax) (disp : Vec3) :
    kMin * normSq3 disp ≤ twiceStrainEnergy3 K disp ∧
      twiceStrainEnergy3 K disp ≤ kMax * normSq3 disp := by
  let qd : Quat := conjQ (vecToQuat (negV3 disp))
  have _ : normSqQ qd = normSqQ (vecToQuat (negV3 disp)) := norm_sq_conj_q (vecToQuat (negV3 disp))
  have hq0 : normSqQ qd - normSqQ (vecToQuat (negV3 disp)) = 0 := by
    dsimp only [qd]
    rw [conj_q_def, vec_to_quat_def, neg_v3_def, norm_sq_q_def, norm_sq_q_def]
    dsimp only
    grind
  rw [← twice_strain_energy3_neg K disp, ← isotropic_tissue_strain_eq kMin disp, ← isotropic_tissue_strain_eq kMax disp]
  have hlo :
      twiceStrainEnergy3 K (negV3 disp) - twiceStrainEnergy3 ⟨kMin, kMin, kMin⟩ disp =
        virtualWallEnergy (K.kx - kMin) disp.x +
          virtualWallEnergy (K.ky - kMin) disp.y +
          virtualWallEnergy (K.kz - kMin) disp.z := by
    rw [twice_strain_energy3_neg,
        virtual_wall_energy_def, virtual_wall_energy_def, virtual_wall_energy_def,
        twice_strain_energy3_def, twice_strain_energy3_def]
    dsimp only
    grind
  have hhi :
      twiceStrainEnergy3 ⟨kMax, kMax, kMax⟩ disp - twiceStrainEnergy3 K (negV3 disp) +
        (normSqQ qd - normSqQ (vecToQuat (negV3 disp))) =
        fenchelQuadGap (kMax - K.kx) (kMax - K.kx) (kMax - K.kx) disp.x 0 +
          fenchelQuadGap (kMax - K.ky) (kMax - K.ky) (kMax - K.ky) disp.y 0 +
          fenchelQuadGap (kMax - K.kz) (kMax - K.kz) (kMax - K.kz) disp.z 0 := by
    rw [twice_strain_energy3_neg, hq0,
        fenchel_quad_gap_diag, fenchel_quad_gap_diag, fenchel_quad_gap_diag,
        twice_strain_energy3_def, twice_strain_energy3_def]
    dsimp only
    grind
  have wx := virtual_wall_energy_nonneg (by have := hK.kx_lo; omega : 0 ≤ K.kx - kMin) disp.x
  have wy := virtual_wall_energy_nonneg (by have := hK.ky_lo; omega : 0 ≤ K.ky - kMin) disp.y
  have wz := virtual_wall_energy_nonneg (by have := hK.kz_lo; omega : 0 ≤ K.kz - kMin) disp.z
  have hx_nn : 0 ≤ kMax - K.kx := by have := hK.kx_hi; omega
  have hy_nn : 0 ≤ kMax - K.ky := by have := hK.ky_hi; omega
  have hz_nn : 0 ≤ kMax - K.kz := by have := hK.kz_hi; omega
  have fx : 0 ≤ fenchelQuadGap (kMax - K.kx) (kMax - K.kx) (kMax - K.kx) disp.x 0 :=
    fenchel_quad_gap_nonneg hx_nn hx_nn (by omega) disp.x 0
  have fy : 0 ≤ fenchelQuadGap (kMax - K.ky) (kMax - K.ky) (kMax - K.ky) disp.y 0 :=
    fenchel_quad_gap_nonneg hy_nn hy_nn (by omega) disp.y 0
  have fz : 0 ≤ fenchelQuadGap (kMax - K.kz) (kMax - K.kz) (kMax - K.kz) disp.z 0 :=
    fenchel_quad_gap_nonneg hz_nn hz_nn (by omega) disp.z 0
  exact ⟨by omega, by omega⟩

end Tawatur.TissueVirtualWallFenchel
