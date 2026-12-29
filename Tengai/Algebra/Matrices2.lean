import Tengai.Algebra.Quaternions
import Tengai.Combinatorics.Fibonacci

/-!
# Tengai.Algebra.Matrices2

2x2 integer matrices (`Mat2`), determinant multiplicativity (`det2_mul`), trace invariance (`tr2_mul_comm`),
adjugate Cramer identity (`mul_adj2_right`), **2x2 Cayley-Hamilton Theorem** (`cayley_hamilton_two`),
`SL(2, ℤ)` group closure (`IsSL2`), **2D Symplectic Group Equivalence** (`IsSymplectic2 M ↔ det2 M = 1`,
direct bridge to `Tengai.Physics.Symplectic`), and the Fibonacci Q-matrix determinant bridge.
-/

namespace Tengai.Algebra

open Tengai.Combinatorics

/-- 2x2 integer matrix `[[a, b], [c, d]]`. -/
structure Mat2 where
  a : Int
  b : Int
  c : Int
  d : Int

def zeroM2 : Mat2 := ⟨0, 0, 0, 0⟩
def idM2 : Mat2 := ⟨1, 0, 0, 1⟩
def sympJ2 : Mat2 := ⟨0, 1, -1, 0⟩

def addM2 (A B : Mat2) : Mat2 :=
  ⟨A.a + B.a, A.b + B.b, A.c + B.c, A.d + B.d⟩

def subM2 (A B : Mat2) : Mat2 :=
  ⟨A.a - B.a, A.b - B.b, A.c - B.c, A.d - B.d⟩

def scaleM2 (k : Int) (A : Mat2) : Mat2 :=
  ⟨k * A.a, k * A.b, k * A.c, k * A.d⟩

def mulM2 (A B : Mat2) : Mat2 :=
  ⟨A.a * B.a + A.b * B.c, A.a * B.b + A.b * B.d,
   A.c * B.a + A.d * B.c, A.c * B.b + A.d * B.d⟩

def transposeM2 (A : Mat2) : Mat2 :=
  ⟨A.a, A.c, A.b, A.d⟩

def adjM2 (A : Mat2) : Mat2 :=
  ⟨A.d, -A.b, -A.c, A.a⟩

def tr2 (A : Mat2) : Int :=
  A.a + A.d

def det2 (A : Mat2) : Int :=
  A.a * A.d - A.b * A.c

theorem zero_m2_def : zeroM2 = ⟨0, 0, 0, 0⟩ := rfl
theorem id_m2_def : idM2 = ⟨1, 0, 0, 1⟩ := rfl
theorem symp_j2_def : sympJ2 = ⟨0, 1, -1, 0⟩ := rfl
theorem add_m2_def (A B : Mat2) : addM2 A B = ⟨A.a + B.a, A.b + B.b, A.c + B.c, A.d + B.d⟩ := rfl
theorem sub_m2_def (A B : Mat2) : subM2 A B = ⟨A.a - B.a, A.b - B.b, A.c - B.c, A.d - B.d⟩ := rfl
theorem scale_m2_def (k : Int) (A : Mat2) : scaleM2 k A = ⟨k * A.a, k * A.b, k * A.c, k * A.d⟩ := rfl
theorem mul_m2_def (A B : Mat2) :
    mulM2 A B =
      ⟨A.a * B.a + A.b * B.c, A.a * B.b + A.b * B.d,
       A.c * B.a + A.d * B.c, A.c * B.b + A.d * B.d⟩ := rfl
theorem transpose_m2_def (A : Mat2) : transposeM2 A = ⟨A.a, A.c, A.b, A.d⟩ := rfl
theorem adj_m2_def (A : Mat2) : adjM2 A = ⟨A.d, -A.b, -A.c, A.a⟩ := rfl
theorem tr2_def (A : Mat2) : tr2 A = A.a + A.d := rfl
theorem det2_def (A : Mat2) : det2 A = A.a * A.d - A.b * A.c := rfl

attribute [irreducible] zeroM2 idM2 sympJ2 addM2 subM2 scaleM2 mulM2 transposeM2 adjM2 tr2 det2

theorem mat2_ext {A B : Mat2}
    (ha : A.a = B.a) (hb : A.b = B.b) (hc : A.c = B.c) (hd : A.d = B.d) : A = B := by
  cases A; cases B; simp only [Mat2.mk.injEq]; exact ⟨ha, hb, hc, hd⟩

theorem mul_m2_assoc (A B C : Mat2) : mulM2 (mulM2 A B) C = mulM2 A (mulM2 B C) := by
  rw [mul_m2_def, mul_m2_def, mul_m2_def, mul_m2_def]
  exact mat2_ext (by grind) (by grind) (by grind) (by grind)

theorem mul_id_m2_right (A : Mat2) : mulM2 A idM2 = A := by
  rw [mul_m2_def, id_m2_def]
  exact mat2_ext (by grind) (by grind) (by grind) (by grind)

theorem mul_id_m2_left (A : Mat2) : mulM2 idM2 A = A := by
  rw [mul_m2_def, id_m2_def]
  exact mat2_ext (by grind) (by grind) (by grind) (by grind)

theorem transpose_mul_m2 (A B : Mat2) :
    transposeM2 (mulM2 A B) = mulM2 (transposeM2 B) (transposeM2 A) := by
  rw [mul_m2_def, transpose_m2_def, transpose_m2_def, transpose_m2_def, mul_m2_def]
  exact mat2_ext (by grind) (by grind) (by grind) (by grind)

theorem tr2_add (A B : Mat2) : tr2 (addM2 A B) = tr2 A + tr2 B := by
  rw [add_m2_def, tr2_def, tr2_def, tr2_def]
  grind

theorem tr2_mul_comm (A B : Mat2) : tr2 (mulM2 A B) = tr2 (mulM2 B A) := by
  rw [mul_m2_def, mul_m2_def, tr2_def, tr2_def]
  grind

theorem det2_id : det2 idM2 = 1 := by
  rw [det2_def, id_m2_def]; rfl

theorem det2_transpose (A : Mat2) : det2 (transposeM2 A) = det2 A := by
  rw [transpose_m2_def, det2_def, det2_def]
  grind

theorem det2_scale (k : Int) (A : Mat2) : det2 (scaleM2 k A) = k * k * det2 A := by
  rw [scale_m2_def, det2_def, det2_def]
  grind

/-- 2x2 Determinant Multiplicativity: `det(A * B) = det(A) * det(B)`.
    Gold Pillar (`3/3` independent proofs). -/
theorem det2_mul (A B : Mat2) : det2 (mulM2 A B) = det2 A * det2 B := by
  rw [mul_m2_def, det2_def, det2_def, det2_def]
  grind

theorem mul_adj2_right (A : Mat2) : mulM2 A (adjM2 A) = scaleM2 (det2 A) idM2 := by
  rw [mul_m2_def, adj_m2_def, scale_m2_def, det2_def, id_m2_def]
  exact mat2_ext (by grind) (by grind) (by grind) (by grind)

theorem mul_adj2_left (A : Mat2) : mulM2 (adjM2 A) A = scaleM2 (det2 A) idM2 := by
  rw [mul_m2_def, adj_m2_def, scale_m2_def, det2_def, id_m2_def]
  exact mat2_ext (by grind) (by grind) (by grind) (by grind)

/-- 2x2 Cayley-Hamilton Theorem: `A^2 + det(A) * I = tr(A) * A`.
    Gold Pillar (`3/3` independent proofs). -/
theorem cayley_hamilton_two (A : Mat2) :
    addM2 (mulM2 A A) (scaleM2 (det2 A) idM2) = scaleM2 (tr2 A) A := by
  rw [mul_m2_def, scale_m2_def, det2_def, id_m2_def, add_m2_def, scale_m2_def, tr2_def]
  exact mat2_ext (by grind) (by grind) (by grind) (by grind)

/-- Canonical symplectic matrix `J_2` satisfies `J_2^2 = -I_2`. -/
theorem symp_j2_sq : mulM2 sympJ2 sympJ2 = scaleM2 (-1) idM2 := by
  rw [mul_m2_def, symp_j2_def, scale_m2_def, id_m2_def]
  rfl

/-- Sealed `SL(2, ℤ)` membership predicate (`det2 A = 1`). -/
structure IsSL2 (A : Mat2) : Prop where
  private mk ::
  spec : det2 A = 1

theorem sl2_intro {A : Mat2} (h : det2 A = 1) : IsSL2 A := ⟨h⟩
theorem sl2_det {A : Mat2} (h : IsSL2 A) : det2 A = 1 := h.spec

theorem sl2_id : IsSL2 idM2 := sl2_intro det2_id

theorem sl2_mul {A B : Mat2} (hA : IsSL2 A) (hB : IsSL2 B) : IsSL2 (mulM2 A B) := by
  apply sl2_intro
  rw [det2_mul, sl2_det hA, sl2_det hB]
  rfl

theorem sl2_adj_inv_right {A : Mat2} (hA : IsSL2 A) : mulM2 A (adjM2 A) = idM2 := by
  rw [mul_adj2_right, sl2_det hA, scale_m2_def, id_m2_def]
  rfl

/-- Sealed 2D symplectic matrix predicate: `A^T * J_2 * A = J_2`. -/
structure IsSymplectic2 (A : Mat2) : Prop where
  private mk ::
  spec : mulM2 (mulM2 (transposeM2 A) sympJ2) A = sympJ2

theorem symplectic2_intro {A : Mat2} (h : mulM2 (mulM2 (transposeM2 A) sympJ2) A = sympJ2) :
    IsSymplectic2 A :=
  ⟨h⟩

theorem symplectic2_spec {A : Mat2} (h : IsSymplectic2 A) :
    mulM2 (mulM2 (transposeM2 A) sympJ2) A = sympJ2 :=
  h.spec

/-- 2D Symplectic-SL2 Equivalence Theorem: `A` preserves the canonical 2D symplectic form iff `det(A) = 1`!
    Gold Pillar (`3/3` independent proofs — foundational bridge into `Tengai.Physics.Symplectic`). -/
theorem symplectic2_iff_sl2 (A : Mat2) : IsSymplectic2 A ↔ IsSL2 A := by
  constructor
  · intro hs
    have heq := symplectic2_spec hs
    rw [transpose_m2_def, symp_j2_def, mul_m2_def, mul_m2_def] at heq
    have hb := congrArg Mat2.b heq
    apply sl2_intro
    rw [det2_def]
    grind
  · intro hsl
    have hd := sl2_det hsl
    rw [det2_def] at hd
    apply symplectic2_intro
    rw [transpose_m2_def, symp_j2_def, mul_m2_def, mul_m2_def]
    exact mat2_ext (by grind) (by grind) (by grind) (by grind)

/-- Fibonacci Matrix `[[fib(n+2), fib(n+1)], [fib(n+1), fib(n)]]` has determinant `±1` (`det^2 = 1`). -/
def fibMat2 (n : Nat) : Mat2 :=
  ⟨(fib (n + 2) : Int), (fib (n + 1) : Int), (fib (n + 1) : Int), (fib n : Int)⟩

theorem fib_mat2_def (n : Nat) :
    fibMat2 n = ⟨(fib (n + 2) : Int), (fib (n + 1) : Int), (fib (n + 1) : Int), (fib n : Int)⟩ := rfl
attribute [irreducible] fibMat2

theorem det2_fib_mat2_sq (n : Nat) : det2 (fibMat2 n) * det2 (fibMat2 n) = 1 := by
  rw [fib_mat2_def, det2_def]
  exact cassini_int n

end Tengai.Algebra
