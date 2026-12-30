import Tengai.Physics.Symplectic

namespace Tawatur.EulerGrowthViaMat2Det

open Tengai.Algebra
open Tengai.Physics

def eulerPropMat (h omegaSq : Int) : Mat2 :=
  ⟨1, h, -(h * omegaSq), 1⟩

theorem euler_step_eq_mat (h omegaSq : Int) (z : Phase2) :
    eulerStep h omegaSq z = applyPhaseM2 (eulerPropMat h omegaSq) z := by
  dsimp [eulerPropMat]
  rw [euler_step_def, apply_phase_m2_def]
  exact phase2_ext (by grind) (by grind)

theorem det2_euler_prop (h omegaSq : Int) :
    det2 (eulerPropMat h omegaSq) = 1 + (h * h) * omegaSq := by
  dsimp [eulerPropMat]
  rw [det2_def]
  grind

theorem harm_apply_euler_mat (h omegaSq : Int) (z : Phase2) :
    harmEnergy omegaSq (applyPhaseM2 (eulerPropMat h omegaSq) z) =
      det2 (eulerPropMat h omegaSq) * harmEnergy omegaSq z := by
  rw [det2_euler_prop]
  dsimp [eulerPropMat]
  rw [apply_phase_m2_def, harm_energy_def, harm_energy_def]
  grind

theorem euler_harm_energy_growth (h omegaSq : Int) (z : Phase2) :
    harmEnergy omegaSq (eulerStep h omegaSq z) =
      (1 + (h * h) * omegaSq) * harmEnergy omegaSq z := by
  rw [euler_step_eq_mat, harm_apply_euler_mat, det2_euler_prop]

end Tawatur.EulerGrowthViaMat2Det
