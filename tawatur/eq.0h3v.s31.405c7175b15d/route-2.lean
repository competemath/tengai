import Tengai.Physics.Symplectic
import Tengai.Geometry.Vec3
import Tengai.Bounds.ConvexOptimization

namespace Tawatur.LeapfrogViaSympFormArea

open Tengai.Algebra
open Tengai.Bounds
open Tengai.Geometry
open Tengai.Physics

def phaseToPlaneVec3 (z : Phase2) : Vec3 := ⟨z.q, z.p, 0⟩

theorem symp_as_e3_cross (z1 z2 : Phase2) :
    sympForm2 z1 z2 = dot3 e3V3 (cross3 (phaseToPlaneVec3 z1) (phaseToPlaneVec3 z2)) := by
  dsimp [phaseToPlaneVec3]
  rw [symp_form2_def, e3_v3_def, cross3_def, dot3_def]
  grind

theorem symp_step_eq_h_mul_shadow (h omegaSq : Int) (z : Phase2) :
    dot3 e3V3 (cross3 (phaseToPlaneVec3 (leapfrogStep h omegaSq z)) (phaseToPlaneVec3 z)) =
      h * verletShadowEnergy h omegaSq z := by
  rw [← symp_as_e3_cross, leapfrog_step_def, leapfrog_mat2_def, apply_phase_m2_def,
      symp_form2_def, verlet_shadow_energy_def]
  dsimp only
  grind

theorem cayley_trace_two_step (h omegaSq : Int) (z : Phase2) :
    dot3 e3V3 (cross3 (phaseToPlaneVec3 (leapfrogStep h omegaSq (leapfrogStep h omegaSq z)))
                      (phaseToPlaneVec3 (leapfrogStep h omegaSq z))) =
      dot3 e3V3 (cross3 (phaseToPlaneVec3 (leapfrogStep h omegaSq z)) (phaseToPlaneVec3 z)) := by
  rw [← symp_as_e3_cross, ← symp_as_e3_cross]
  exact leapfrog_preserves_phase_area h omegaSq (leapfrogStep h omegaSq z) z

theorem bregman_shadow_zero (h omegaSq : Int) (z : Phase2) :
    bregmanSq (verletShadowEnergy h omegaSq (leapfrogStep h omegaSq z))
      (verletShadowEnergy h omegaSq z) = 0 := by
  if hh : h = 0 then
    subst hh
    rw [leapfrog_step_def, leapfrog_mat2_def, apply_phase_m2_def,
        verlet_shadow_energy_def, verlet_shadow_energy_def, bregman_sq_def]
    dsimp only
    grind
  else
    have hc := cayley_trace_two_step h omegaSq z
    rw [symp_step_eq_h_mul_shadow, symp_step_eq_h_mul_shadow] at hc
    have hdiff : h * (verletShadowEnergy h omegaSq (leapfrogStep h omegaSq z) -
        verletShadowEnergy h omegaSq z) = 0 := by grind
    rcases Int.mul_eq_zero.mp hdiff with hz | heq
    · exact False.elim (hh hz)
    · rw [bregman_sq_def]; grind

theorem leapfrog_shadow_energy_conserved (h omegaSq : Int) (z : Phase2) :
    verletShadowEnergy h omegaSq (leapfrogStep h omegaSq z) =
      verletShadowEnergy h omegaSq z :=
  (bregman_sq_zero_iff _ _).mp (bregman_shadow_zero h omegaSq z)

end Tawatur.LeapfrogViaSympFormArea
