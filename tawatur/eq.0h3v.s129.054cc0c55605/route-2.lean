import Tengai.Bounds.ConvexOptimization

namespace Tawatur.Bregman3PtTranslationHuber

open Tengai.Bounds

theorem sq_via_moreau_zero (u : Int) : u * u = bregmanSq u 0 := by
  have hm := twice_huber_moreau_identity 0 u
  have hz : twiceHuber 0 u = 0 := by
    if hu : 0 ≤ u then
      rw [twice_huber_pos_linear_zone (by omega) hu]
      omega
    else
      rw [twice_huber_neg_linear_zone (by omega) (by omega)]
      omega
  have hst : softThresh 0 u = u := by
    if hu : 0 ≤ u then
      rw [soft_thresh_pos_zone (by omega) hu]
      omega
    else
      rw [soft_thresh_neg_zone (by omega) (by omega)]
      omega
  rw [hz, hst] at hm
  have hs := bregman_sq_scale u 1 0
  have h1 : bregmanSq 1 0 = 1 := by rw [bregman_sq_def]; decide
  have hu1 : u * 1 = u := by omega
  have hu0 : u * 0 = 0 := by omega
  rw [h1, hu1, hu0] at hs
  omega

theorem shift_to_origin (a b : Int) : bregmanSq a b = (a - b) * (a - b) := by
  have hs := bregman_sq_shift (-b) a b
  have hb0 : b + (-b) = 0 := by omega
  have hab : a + (-b) = a - b := by omega
  rw [hb0, hab, ← sq_via_moreau_zero (a - b)] at hs
  exact hs.symm

theorem sum_sq_binomial (u v : Int) :
    (u + v) * (u + v) = u * u + v * v + 2 * (u * v) := by
  grind

theorem bregman_sq_three_point (x y z : Int) :
    bregmanSq x z = bregmanSq x y + bregmanSq y z + 2 * ((x - y) * (y - z)) := by
  rw [shift_to_origin x z, shift_to_origin x y, shift_to_origin y z]
  have hsplit : x - z = (x - y) + (y - z) := by omega
  rw [hsplit, sum_sq_binomial]

end Tawatur.Bregman3PtTranslationHuber
