import Tengai.Bounds.KalmanMPC
import Tengai.Algebra.Matrices2

namespace Tawatur.FenchelMat2Bregman

open Tengai.Algebra
open Tengai.Bounds

theorem fenchel_quad_gap_nonneg {a b c : Int}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hdisc : c * c ≤ a * b) (x y : Int) :
    0 ≤ fenchelQuadGap a b c x y := by
  let G : Mat2 := ⟨a, c, c, b⟩
  have hdet : 0 ≤ det2 G := by
    dsimp only [G]
    rw [det2_def]
    dsimp only
    omega
  by_cases hbz : b = 0
  · subst hbz
    have hc0 : c = 0 := by
      have hb0 : 0 ≤ bregmanSq c 0 := bregman_sq_nonneg c 0
      rw [bregman_sq_def] at hb0
      have hce : (c - 0) * (c - 0) = c * c := by grind
      have hcz : (c - 0) * (c - 0) = 0 := by omega
      exact (bregman_sq_zero_iff c 0).mp (by rw [bregman_sq_def]; exact hcz)
    subst hc0
    rw [fenchel_quad_gap_def]
    have hax : 0 ≤ a * bregmanSq x 0 := Int.mul_nonneg ha (bregman_sq_nonneg x 0)
    rw [bregman_sq_def] at hax
    have heq : a * ((x - 0) * (x - 0)) = a * (x * x) + 0 * (y * y) - 2 * 0 * (x * y) := by grind
    omega
  · have hbpos : 0 < b := by omega
    have hid :
        b * fenchelQuadGap a b c x y =
          bregmanSq (b * y) (c * x) + det2 G * bregmanSq x 0 := by
      dsimp only [G]
      rw [fenchel_quad_gap_def, det2_def, bregman_sq_def, bregman_sq_def]
      dsimp only
      grind
    have t1 : 0 ≤ bregmanSq (b * y) (c * x) := bregman_sq_nonneg (b * y) (c * x)
    have t2 : 0 ≤ det2 G * bregmanSq x 0 := Int.mul_nonneg hdet (bregman_sq_nonneg x 0)
    have hprod : 0 ≤ b * fenchelQuadGap a b c x y := by omega
    by_cases hneg : fenchelQuadGap a b c x y < 0
    · have hlt := Int.mul_lt_mul_of_pos_left hneg hbpos
      omega
    · omega

end Tawatur.FenchelMat2Bregman
