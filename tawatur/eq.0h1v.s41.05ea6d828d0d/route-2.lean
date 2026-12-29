import Tengai.Physics.Symplectic

namespace Tawatur.FibMat2SympArea

open Tengai.Combinatorics
open Tengai.Algebra
open Tengai.Physics

def fibVec (n : Nat) : Phase2 := ⟨(fib (n + 1) : Int), (fib n : Int)⟩

theorem symp_consec_fib_sq (n : Nat) :
    sympForm2 (fibVec (n + 1)) (fibVec n) * sympForm2 (fibVec (n + 1)) (fibVec n) = 1 := by
  induction n with
  | zero =>
    dsimp [fibVec]
    rw [symp_form2_def, fib_zero, fib_one, fib_two]
    decide
  | succ k ih =>
    have hstep : sympForm2 (fibVec (k + 2)) (fibVec (k + 1)) = -sympForm2 (fibVec (k + 1)) (fibVec k) := by
      dsimp [fibVec]
      rw [symp_form2_def, symp_form2_def]
      have h3eq : k + 2 + 1 = k + 3 := by omega
      have h2eq : k + 1 + 1 = k + 2 := by omega
      rw [h3eq, h2eq]
      have hf3 : fib (k + 3) = fib (k + 1) + fib (k + 2) := fib_add_two (k + 1)
      have hf2 : fib (k + 2) = fib k + fib (k + 1) := fib_add_two k
      dsimp only
      rw [hf3]
      have c1 : ((fib (k + 1) + fib (k + 2) : Nat) : Int) = (fib (k + 1) : Int) + (fib (k + 2) : Int) := rfl
      rw [c1, hf2]
      have c2 : ((fib k + fib (k + 1) : Nat) : Int) = (fib k : Int) + (fib (k + 1) : Int) := rfl
      rw [c2]
      grind
    rw [hstep]
    grind

theorem symp_fib_mat_eval (n : Nat) :
    sympForm2 (applyPhaseM2 (fibMat2 n) ⟨1, 0⟩) (applyPhaseM2 (fibMat2 n) ⟨0, 1⟩) =
      sympForm2 (fibVec (n + 1)) (fibVec n) := by
  dsimp [fibVec]
  rw [fib_mat2_def, apply_phase_m2_def, apply_phase_m2_def, symp_form2_def, symp_form2_def]
  dsimp only
  grind

theorem det2_fib_mat2_sq (n : Nat) : det2 (fibMat2 n) * det2 (fibMat2 n) = 1 := by
  have h1 := symp_form2_apply_mat2 (fibMat2 n) ⟨1, 0⟩ ⟨0, 1⟩
  have hb : sympForm2 ⟨1, 0⟩ ⟨0, 1⟩ = 1 := by rw [symp_form2_def]; decide
  rw [hb, symp_fib_mat_eval] at h1
  have hsq := symp_consec_fib_sq n
  grind

end Tawatur.FibMat2SympArea
