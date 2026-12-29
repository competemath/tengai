import Tengai.Algebra.Matrices2
import Tengai.Bounds.ConvexOptimization

namespace Tawatur.CauchyMat2Det

open Tengai.Algebra
open Tengai.Bounds

def conformalLeft (a b : Int) : Mat2 := ⟨a, -b, b, a⟩
def conformalRight (c d : Int) : Mat2 := ⟨c, d, -d, c⟩

theorem det2_conformal_left (a b : Int) : det2 (conformalLeft a b) = a * a + b * b := by
  dsimp [conformalLeft]
  rw [det2_def]
  grind

theorem det2_conformal_right (c d : Int) : det2 (conformalRight c d) = c * c + d * d := by
  dsimp [conformalRight]
  rw [det2_def]
  grind

theorem det2_conformal_prod_bregman (a b c d : Int) :
    det2 (mulM2 (conformalLeft a b) (conformalRight c d)) =
      (a * c + b * d) * (a * c + b * d) + bregmanSq (a * d) (b * c) := by
  dsimp [conformalLeft, conformalRight]
  rw [mul_m2_def, det2_def, bregman_sq_def]
  grind

theorem cauchy_schwarz_two (a b c d : Int) :
    (a * c + b * d) * (a * c + b * d) ≤ (a * a + b * b) * (c * c + d * d) := by
  have hm := det2_mul (conformalLeft a b) (conformalRight c d)
  rw [det2_conformal_left, det2_conformal_right, det2_conformal_prod_bregman] at hm
  have hnn := bregman_sq_nonneg (a * d) (b * c)
  omega

end Tawatur.CauchyMat2Det
