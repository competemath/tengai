import Tengai.Physics.Symplectic

namespace Tawatur.Det2MulSymplecticForm

open Tengai.Algebra
open Tengai.Physics

def basisQ : Phase2 := ⟨1, 0⟩
def basisP : Phase2 := ⟨0, 1⟩

theorem symp_basis_one : sympForm2 basisQ basisP = 1 := by
  dsimp [basisQ, basisP]
  rw [symp_form2_def]
  decide

theorem symp_eval_det (M : Mat2) :
    sympForm2 (applyPhaseM2 M basisQ) (applyPhaseM2 M basisP) = det2 M := by
  rw [symp_form2_apply_mat2, symp_basis_one]
  omega

theorem det2_mul (A B : Mat2) : det2 (mulM2 A B) = det2 A * det2 B := by
  rw [← symp_eval_det (mulM2 A B), apply_phase_m2_comp, apply_phase_m2_comp,
      symp_form2_apply_mat2 A, symp_eval_det B]

end Tawatur.Det2MulSymplecticForm
