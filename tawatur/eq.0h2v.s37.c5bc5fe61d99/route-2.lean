import Tengai.Algebra.Matrices2

namespace Tawatur.Det2MulAdjugate

open Tengai.Algebra

theorem adj_mul_reverse (A B : Mat2) :
    adjM2 (mulM2 A B) = mulM2 (adjM2 B) (adjM2 A) := by
  rw [mul_m2_def, adj_m2_def, adj_m2_def, adj_m2_def, mul_m2_def]
  exact mat2_ext (by grind) (by grind) (by grind) (by grind)

theorem mul_scale_id_right (M : Mat2) (c : Int) :
    mulM2 M (scaleM2 c idM2) = scaleM2 c M := by
  rw [scale_m2_def, id_m2_def, mul_m2_def, scale_m2_def]
  exact mat2_ext (by grind) (by grind) (by grind) (by grind)

theorem scale_pull_left (c : Int) (M N : Mat2) :
    mulM2 (scaleM2 c M) N = scaleM2 c (mulM2 M N) := by
  rw [scale_m2_def, mul_m2_def, mul_m2_def, scale_m2_def]
  exact mat2_ext (by grind) (by grind) (by grind) (by grind)

theorem scale_id_inj {u v : Int} (h : scaleM2 u idM2 = scaleM2 v idM2) : u = v := by
  rw [scale_m2_def, scale_m2_def, id_m2_def] at h
  have ha := congrArg Mat2.a h
  dsimp only at ha
  omega

theorem det2_mul (A B : Mat2) : det2 (mulM2 A B) = det2 A * det2 B := by
  apply scale_id_inj
  rw [← mul_adj2_right (mulM2 A B), adj_mul_reverse, ← mul_m2_assoc,
      mul_m2_assoc A B (adjM2 B), mul_adj2_right B, mul_scale_id_right,
      scale_pull_left, mul_adj2_right A, scale_m2_def, scale_m2_def, scale_m2_def, id_m2_def]
  exact mat2_ext (by grind) (by grind) (by grind) (by grind)

end Tawatur.Det2MulAdjugate
