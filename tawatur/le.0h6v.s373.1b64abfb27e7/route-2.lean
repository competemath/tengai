import Tengai.Algebra.Quaternions
import Tengai.Bounds.ConvexOptimization

namespace Tawatur.CS3ViaQuatPure

open Tengai.Algebra
open Tengai.Bounds

def pureQ (x y z : Int) : Quat := ⟨0, x, y, z⟩

theorem norm_pure_q (x y z : Int) :
    normSqQ (pureQ x y z) = x * x + y * y + z * z := by
  dsimp [pureQ]
  rw [norm_sq_q_def]
  grind

theorem pure_mul_norm_decomp (a1 a2 a3 b1 b2 b3 : Int) :
    normSqQ (mulQ (pureQ a1 a2 a3) (pureQ (-b1) (-b2) (-b3))) =
      (a1 * b1 + a2 * b2 + a3 * b3) * (a1 * b1 + a2 * b2 + a3 * b3) +
        bregmanSq (a2 * b3) (a3 * b2) +
        bregmanSq (a3 * b1) (a1 * b3) +
        bregmanSq (a1 * b2) (a2 * b1) := by
  dsimp [pureQ]
  rw [mul_q_def, norm_sq_q_def, bregman_sq_def, bregman_sq_def, bregman_sq_def]
  grind

theorem cauchy_schwarz_three (a1 a2 a3 b1 b2 b3 : Int) :
    (a1 * b1 + a2 * b2 + a3 * b3) * (a1 * b1 + a2 * b2 + a3 * b3) ≤
      (a1 * a1 + a2 * a2 + a3 * a3) * (b1 * b1 + b2 * b2 + b3 * b3) := by
  have hm := norm_sq_mul_q (pureQ a1 a2 a3) (pureQ (-b1) (-b2) (-b3))
  rw [pure_mul_norm_decomp, norm_pure_q, norm_pure_q] at hm
  have h1 := bregman_sq_nonneg (a2 * b3) (a3 * b2)
  have h2 := bregman_sq_nonneg (a3 * b1) (a1 * b3)
  have h3 := bregman_sq_nonneg (a1 * b2) (a2 * b1)
  have hneg : (-b1) * (-b1) + (-b2) * (-b2) + (-b3) * (-b3) = b1 * b1 + b2 * b2 + b3 * b3 := by grind
  rw [hneg] at hm
  omega

end Tawatur.CS3ViaQuatPure
