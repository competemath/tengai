import Tengai.Bounds.KalmanMPC
import Tengai.Algebra.Gaussian

namespace Tawatur.FenchelDiffSqNatAbs

open Tengai.Algebra
open Tengai.Bounds

private theorem sq_nonneg_via_nat_abs (z : Int) : 0 ≤ z * z := by
  rw [← nat_abs_sq_eq z]
  exact Int.natCast_nonneg _

theorem fenchel_quad_gap_nonneg {a b c : Int}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hdisc : c * c ≤ a * b) (x y : Int) :
    0 ≤ fenchelQuadGap a b c x y := by
  let U : Int := a * (x * x)
  let V : Int := b * (y * y)
  let W : Int := c * (x * y)
  have hU : 0 ≤ U := Int.mul_nonneg ha (sq_nonneg_via_nat_abs x)
  have hV : 0 ≤ V := Int.mul_nonneg hb (sq_nonneg_via_nat_abs y)
  have hUV : W * W ≤ U * V := by
    dsimp only [U, V, W]
    have hxy : 0 ≤ (x * y) * (x * y) := sq_nonneg_via_nat_abs (x * y)
    have hm := Int.mul_le_mul_of_nonneg_right hdisc hxy
    have e1 : (c * c) * ((x * y) * (x * y)) = (c * (x * y)) * (c * (x * y)) := by grind
    have e2 : (a * b) * ((x * y) * (x * y)) = (a * (x * x)) * (b * (y * y)) := by grind
    omega
  rw [fenchel_quad_gap_def]
  have htarget : a * (x * x) + b * (y * y) - 2 * c * (x * y) = U + V - 2 * W := by
    dsimp only [U, V, W]
    grind
  rw [htarget]
  by_cases hw : W ≤ 0
  · omega
  · have hwpos : 0 < W := by omega
    have hpos_sum : 0 < U + V + 2 * W := by omega
    have hdiff :
        (U + V - 2 * W) * (U + V + 2 * W) =
          (U - V) * (U - V) + 4 * (U * V - W * W) := by grind
    have hsq : 0 ≤ (U - V) * (U - V) := sq_nonneg_via_nat_abs (U - V)
    have hprod : 0 ≤ (U + V - 2 * W) * (U + V + 2 * W) := by omega
    by_cases hneg : U + V - 2 * W < 0
    · have hlt := Int.mul_lt_mul_of_pos_right hneg hpos_sum
      omega
    · omega

end Tawatur.FenchelDiffSqNatAbs
