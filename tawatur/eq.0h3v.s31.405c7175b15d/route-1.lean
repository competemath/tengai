import Tengai.Physics.Symplectic

namespace Tawatur.LeapfrogViaDriftKickFactor

open Tengai.Algebra
open Tengai.Physics

def kickMat (h omegaSq : Int) : Mat2 := ⟨1, 0, -(h * omegaSq), 1⟩
def driftMat (h : Int) : Mat2 := ⟨1, h, 0, 1⟩

theorem kick_drift_sl2 (h omegaSq : Int) :
    IsSL2 (kickMat h omegaSq) ∧ IsSL2 (driftMat h) := by
  refine ⟨sl2_intro (by dsimp [kickMat]; rw [det2_def]; grind),
          sl2_intro (by dsimp [driftMat]; rw [det2_def]; grind)⟩

theorem leapfrog_factor_kick_drift (h omegaSq : Int) :
    leapfrogMat2 h omegaSq = mulM2 (kickMat h omegaSq) (driftMat h) ∧
      det2 (mulM2 (kickMat h omegaSq) (driftMat h)) = 1 := by
  have hsl := sl2_mul (kick_drift_sl2 h omegaSq).1 (kick_drift_sl2 h omegaSq).2
  refine ⟨?_, sl2_det hsl⟩
  dsimp [driftMat, kickMat]
  rw [leapfrog_mat2_def, mul_m2_def]
  exact mat2_ext (by grind) (by grind) (by grind) (by grind)

theorem shadow_as_harm_plus_corr (h omegaSq : Int) (z : Phase2) :
    verletShadowEnergy h omegaSq z =
      harmEnergy omegaSq z + h * omegaSq * (z.q * z.p) := by
  rw [verlet_shadow_energy_def, harm_energy_def]

theorem kick_drift_preserves_form (h omegaSq : Int) (z : Phase2) :
    let z1 := applyPhaseM2 (driftMat h) z
    let z2 := applyPhaseM2 (kickMat h omegaSq) z1
    harmEnergy omegaSq z2 + h * omegaSq * (z2.q * z2.p) =
      harmEnergy omegaSq z + h * omegaSq * (z.q * z.p) := by
  dsimp [kickMat, driftMat]
  rw [apply_phase_m2_def, apply_phase_m2_def, harm_energy_def, harm_energy_def]
  dsimp only
  grind

theorem leapfrog_shadow_energy_conserved (h omegaSq : Int) (z : Phase2) :
    verletShadowEnergy h omegaSq (leapfrogStep h omegaSq z) =
      verletShadowEnergy h omegaSq z := by
  rw [leapfrog_step_def, (leapfrog_factor_kick_drift h omegaSq).1, apply_phase_m2_comp,
      shadow_as_harm_plus_corr, shadow_as_harm_plus_corr]
  exact kick_drift_preserves_form h omegaSq z

end Tawatur.LeapfrogViaDriftKickFactor
