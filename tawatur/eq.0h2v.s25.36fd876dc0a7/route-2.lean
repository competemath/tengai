import Tengai.Algebra.Quaternions
import Tengai.Algebra.Matrices2
import Tengai.Bounds.ConvexOptimization

namespace Tawatur.QuatConjMat2Block

open Tengai.Algebra
open Tengai.Bounds

def realSkewBlock (w x : Int) : Mat2 := ⟨w, -x, x, w⟩

theorem transpose_real_skew (w x : Int) :
    transposeM2 (realSkewBlock w x) = realSkewBlock w (-x) := by
  dsimp [realSkewBlock]
  rw [transpose_m2_def]
  exact mat2_ext rfl (by grind) (by grind) rfl

theorem eq_of_bregman_zero {u v : Int} (h : bregmanSq u v = 0) : u = v :=
  (bregman_sq_zero_iff u v).mp h

theorem quat_w_conj_mul (p q : Quat) :
    bregmanSq (conjQ (mulQ p q)).w (mulQ (conjQ q) (conjQ p)).w = 0 := by
  have ht := transpose_mul_m2 (realSkewBlock p.w p.x) (realSkewBlock q.w q.x)
  rw [mul_q_def, conj_q_def, conj_q_def, conj_q_def, mul_q_def, bregman_sq_def]
  grind

theorem quat_xyz_conj_mul (p q : Quat) :
    bregmanSq (conjQ (mulQ p q)).x (mulQ (conjQ q) (conjQ p)).x = 0 ∧
      bregmanSq (conjQ (mulQ p q)).y (mulQ (conjQ q) (conjQ p)).y = 0 ∧
      bregmanSq (conjQ (mulQ p q)).z (mulQ (conjQ q) (conjQ p)).z = 0 := by
  rw [mul_q_def, conj_q_def, conj_q_def, conj_q_def, mul_q_def,
      bregman_sq_def, bregman_sq_def, bregman_sq_def]
  exact ⟨by grind, by grind, by grind⟩

theorem conj_mul_q (p q : Quat) : conjQ (mulQ p q) = mulQ (conjQ q) (conjQ p) := by
  have hw := eq_of_bregman_zero (quat_w_conj_mul p q)
  have hxyz := quat_xyz_conj_mul p q
  exact quat_ext hw (eq_of_bregman_zero hxyz.1)
    (eq_of_bregman_zero hxyz.2.1) (eq_of_bregman_zero hxyz.2.2)

end Tawatur.QuatConjMat2Block
