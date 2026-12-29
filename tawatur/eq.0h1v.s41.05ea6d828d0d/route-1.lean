import Tengai.Algebra.Matrices2

namespace Tawatur.FibMat2StepDet

open Tengai.Combinatorics
open Tengai.Algebra

def qFib : Mat2 := ⟨1, 1, 1, 0⟩

theorem fib_mat2_zero_det : det2 (fibMat2 0) = -1 := by
  rw [fib_mat2_def, det2_def, fib_zero, fib_one, fib_two]
  decide

theorem fib_mat2_step_mul (k : Nat) :
    fibMat2 (k + 1) = mulM2 qFib (fibMat2 k) := by
  dsimp [qFib]
  rw [fib_mat2_def, fib_mat2_def, mul_m2_def]
  have h3eq : k + 1 + 2 = k + 3 := by omega
  have h2eq : k + 1 + 1 = k + 2 := by omega
  rw [h3eq, h2eq]
  have h3 : fib (k + 3) = fib (k + 1) + fib (k + 2) := fib_add_two (k + 1)
  have h2 : fib (k + 2) = fib k + fib (k + 1) := fib_add_two k
  exact mat2_ext (by dsimp only; omega) (by dsimp only; omega) (by grind) (by grind)

theorem det2_qfib : det2 qFib = -1 := by
  dsimp [qFib]
  rw [det2_def]
  decide

theorem det2_fib_mat2_sq (n : Nat) : det2 (fibMat2 n) * det2 (fibMat2 n) = 1 := by
  induction n with
  | zero =>
    rw [fib_mat2_zero_det]
    decide
  | succ k ih =>
    rw [fib_mat2_step_mul k, det2_mul, det2_qfib]
    grind

end Tawatur.FibMat2StepDet
