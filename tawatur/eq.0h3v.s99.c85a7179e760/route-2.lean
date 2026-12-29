import Tengai.Physics.Symplectic
import Tengai.Bounds.ConvexOptimization

namespace Tawatur.EulerGrowthViaBregman3Pt

open Tengai.Bounds
open Tengai.Physics

theorem harm_as_bregman (omegaSq : Int) (z : Phase2) :
    harmEnergy omegaSq z = omegaSq * bregmanSq z.q 0 + bregmanSq z.p 0 := by
  have hm := twice_huber_moreau_identity 0 z.p
  have hz : twiceHuber 0 z.p = 0 := by
    if hp : 0 ≤ z.p then rw [twice_huber_pos_linear_zone (by omega) hp]; omega
    else rw [twice_huber_neg_linear_zone (by omega) (by omega)]; omega
  have hs : softThresh 0 z.p = z.p := by
    if hp : 0 ≤ z.p then rw [soft_thresh_pos_zone (by omega) hp]; omega
    else rw [soft_thresh_neg_zone (by omega) (by omega)]; omega
  rw [hz, hs] at hm
  rw [harm_energy_def, bregman_sq_def, bregman_sq_def]
  grind

theorem bregman_step_q (h : Int) (z : Phase2) :
    bregmanSq (z.q + h * z.p) 0 =
      bregmanSq z.q 0 + (h * h) * bregmanSq z.p 0 + 2 * (h * z.q * z.p) := by
  have h3 := bregman_sq_three_point z.q 0 (-(h * z.p))
  rw [bregman_sq_def, bregman_sq_def, bregman_sq_def] at h3
  rw [bregman_sq_def, bregman_sq_def, bregman_sq_def]
  grind

theorem bregman_step_p (h omegaSq : Int) (z : Phase2) :
    bregmanSq (z.p - h * omegaSq * z.q) 0 =
      bregmanSq z.p 0 + (h * h * omegaSq * omegaSq) * bregmanSq z.q 0 - 2 * (h * omegaSq * z.q * z.p) := by
  have h3 := bregman_sq_three_point z.p 0 (h * omegaSq * z.q)
  rw [bregman_sq_def, bregman_sq_def, bregman_sq_def] at h3
  rw [bregman_sq_def, bregman_sq_def, bregman_sq_def]
  grind

theorem euler_harm_energy_growth (h omegaSq : Int) (z : Phase2) :
    harmEnergy omegaSq (eulerStep h omegaSq z) =
      (1 + (h * h) * omegaSq) * harmEnergy omegaSq z := by
  rw [harm_as_bregman, harm_as_bregman, euler_step_def]
  dsimp only
  rw [bregman_step_q, bregman_step_p]
  grind

end Tawatur.EulerGrowthViaBregman3Pt
