import Tengai.Algebra.Matrices2
import Tengai.Bounds.ConvexOptimization

namespace Tawatur.EulerFourSqMat2

open Tengai.Algebra
open Tengai.Bounds

theorem euler_four_sq_int_via_det2 (a1 a2 a3 a4 b1 b2 b3 b4 : Int) :
    (a1 * b1 - a2 * b2 - a3 * b3 - a4 * b4) * (a1 * b1 - a2 * b2 - a3 * b3 - a4 * b4) +
    (a1 * b2 + a2 * b1 + a3 * b4 - a4 * b3) * (a1 * b2 + a2 * b1 + a3 * b4 - a4 * b3) +
    (a1 * b3 - a2 * b4 + a3 * b1 + a4 * b2) * (a1 * b3 - a2 * b4 + a3 * b1 + a4 * b2) +
    (a1 * b4 + a2 * b3 - a3 * b2 + a4 * b1) * (a1 * b4 + a2 * b3 - a3 * b2 + a4 * b1) =
      (a1 * a1 + a2 * a2 + a3 * a3 + a4 * a4) * (b1 * b1 + b2 * b2 + b3 * b3 + b4 * b4) := by
  have d1 := det2_mul ⟨a1, -a2, a2, a1⟩ ⟨b1, b2, -b2, b1⟩
  have d2 := det2_mul ⟨a3, -a4, a4, a3⟩ ⟨b3, b4, -b4, b3⟩
  rw [mul_m2_def, det2_def, det2_def, det2_def] at d1 d2
  grind

theorem build_sum_four_from_int (w x y z : Int) {k : Nat}
    (h : w * w + x * x + y * y + z * z = (k : Int)) : SumFourSq k := by
  have hw := nat_abs_sq_eq w
  have hx := nat_abs_sq_eq x
  have hy := nat_abs_sq_eq y
  have hz := nat_abs_sq_eq z
  have hk : (w.natAbs * w.natAbs + x.natAbs * x.natAbs) +
      (y.natAbs * y.natAbs + z.natAbs * z.natAbs) = k := by omega
  rw [← hk]
  exact sum_two_sq_add_to_four (sum_two_sq_intro w.natAbs x.natAbs) (sum_two_sq_intro y.natAbs z.natAbs)

theorem sum_four_sq_mul {m n : Nat} (hm : SumFourSq m) (hn : SumFourSq n) : SumFourSq (m * n) := by
  obtain ⟨a1, a2, a3, a4, ha⟩ := hm.spec
  obtain ⟨b1, b2, b3, b4, hb⟩ := hn.spec
  have hid := euler_four_sq_int_via_det2
    (a1 : Int) (a2 : Int) (a3 : Int) (a4 : Int)
    (b1 : Int) (b2 : Int) (b3 : Int) (b4 : Int)
  have hmn : ((a1 : Int) * a1 + (a2 : Int) * a2 + (a3 : Int) * a3 + (a4 : Int) * a4) *
      ((b1 : Int) * b1 + (b2 : Int) * b2 + (b3 : Int) * b3 + (b4 : Int) * b4) = ((m * n : Nat) : Int) := by
    rw [← ha, ← hb]; grind
  rw [hmn] at hid
  exact build_sum_four_from_int _ _ _ _ hid

end Tawatur.EulerFourSqMat2
