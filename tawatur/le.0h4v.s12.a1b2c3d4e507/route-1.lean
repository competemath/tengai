import Tengai.Bounds.Inequalities

/-!
# Alternate Route 1 for `Tengai.Bounds.cauchy_schwarz_two`: Non-Negative Quadratic Discriminant

Evaluates the everywhere non-negative quadratic `Q(t) = (a * t + c)^2 + (b * t + d)^2` at scaled
integer point `s = -(a * c + b * d)`, deriving `B^2 ≤ A * C` without Lagrange's identity.
-/

namespace Tawatur.CauchyQuad

open Tengai.Bounds

theorem quad_discriminant_nonpos {A B C : Int}
    (hquad : ∀ u v : Int, 0 ≤ A * u * u + 2 * B * u * v + C * v * v) :
    B * B ≤ A * C := by
  have h1 := hquad (-B) A
  have hid : A * (-B) * (-B) + 2 * B * (-B) * A + C * A * A = A * (A * C - B * B) := by grind
  rw [hid] at h1
  if hA0 : A = 0 then
    have hB0 : B = 0 := by
      have hp := hquad 1 1
      have hm := hquad (-1) 1
      have hp2 := hquad (C + 1) 1
      have hm2 := hquad (-(C + 1)) 1
      rw [hA0] at hp hm hp2 hm2
      if hBpos : 0 < B then
        have hneg := hquad (-(C + 1)) 1
        rw [hA0] at hneg
        have hlt : 2 * B * (-(C + 1)) * 1 + C * 1 * 1 < 0 := by
          have hC0 : 0 ≤ C := by
            have hz := hquad 0 1
            rw [hA0] at hz
            omega
          have h1b : 1 ≤ B := by omega
          have hmul : 2 * 1 * (C + 1) ≤ 2 * B * (C + 1) := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
          have hneg_eq : 2 * B * (-(C + 1)) * 1 = -(2 * B * (C + 1)) := by grind
          omega
        omega
      else if hBneg : B < 0 then
        have hpos := hquad (C + 1) 1
        rw [hA0] at hpos
        have hC0 : 0 ≤ C := by
          have hz := hquad 0 1
          rw [hA0] at hz
          omega
        have hmul : 2 * 1 * (C + 1) ≤ 2 * (-B) * (C + 1) := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        have hpos_eq : 2 * B * (C + 1) * 1 = -(2 * (-B) * (C + 1)) := by grind
        omega
      else
        omega
    rw [hA0, hB0]
    omega
  else
    have hAnonneg : 0 ≤ A := by
      have hu := hquad 1 0
      grind
    have hApos : 0 < A := by omega
    apply Classical.byContradiction
    intro hnot
    have hlt : A * C - B * B < 0 := by omega
    have hneg : A * (A * C - B * B) < 0 := by
      have hm : 1 * 1 ≤ A * (-(A * C - B * B)) := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
      have heq : A * (-(A * C - B * B)) = -(A * (A * C - B * B)) := by grind
      omega
    omega

theorem homogenized_norm_nonneg (a b c d u v : Int) :
    0 ≤ (a * a + b * b) * u * u + 2 * (a * c + b * d) * u * v + (c * c + d * d) * v * v := by
  have h1 := int_sq_nonneg (a * u + c * v)
  have h2 := int_sq_nonneg (b * u + d * v)
  have hexp : (a * u + c * v) * (a * u + c * v) + (b * u + d * v) * (b * u + d * v) =
      (a * a + b * b) * u * u + 2 * (a * c + b * d) * u * v + (c * c + d * d) * v * v := by grind
  omega

theorem cauchy_schwarz_two (a b c d : Int) :
    (a * c + b * d) * (a * c + b * d) ≤ (a * a + b * b) * (c * c + d * d) :=
  quad_discriminant_nonpos (homogenized_norm_nonneg a b c d)

end Tawatur.CauchyQuad
