import Tengai.Arithmetic.Modular
import Tengai.Combinatorics.Sums
import Tengai.Combinatorics.Fibonacci

/-!
# Tengai.Combinatorics.Binomial

Pascal binomial coefficients (`choose`), row sums (`binomRowSum`), Faulhaber's sum of squares (`sqSum`),
Hockey-Stick identity (`hockey_stick_choose`), geometric power-of-two sums (`pow2Sum`), and cross-cone
divisibility bridges into `Tengai.Arithmetic`.
-/

namespace Tengai.Combinatorics

open Tengai.Arithmetic

/-- Binomial coefficient `C(n, k)`, sealed as `@[irreducible]` after its Pascal recursion API lemmas. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl

theorem choose_zero_succ (k : Nat) : choose 0 (k + 1) = 0 := rfl

theorem choose_succ_succ (n k : Nat) :
    choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl

attribute [irreducible] choose

theorem choose_one_right (n : Nat) : choose n 1 = n := by
  induction n with
  | zero => exact choose_zero_succ 0
  | succ m ih =>
    rw [choose_succ_succ, choose_zero_right, ih]
    omega

theorem choose_gt_zero {n k : Nat} (hlt : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero =>
    match k with
    | 0 => omega
    | j + 1 => exact choose_zero_succ j
  | succ m ih =>
    match k with
    | 0 => omega
    | j + 1 =>
      rw [choose_succ_succ, ih (by omega), ih (by omega)]

theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => exact choose_zero_right 0
  | succ m ih =>
    rw [choose_succ_succ, ih, choose_gt_zero (by omega)]

theorem choose_pos {n k : Nat} (hle : k ≤ n) : 0 < choose n k := by
  induction n generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    rw [hk0, choose_zero_right]
    omega
  | succ m ih =>
    match k with
    | 0 =>
      rw [choose_zero_right]
      omega
    | j + 1 =>
      rw [choose_succ_succ]
      if hjm : j + 1 ≤ m then
        have hp := ih hjm
        omega
      else
        have hj : j ≤ m := by omega
        have hp := ih hj
        omega

theorem choose_symm_step (n : Nat) : choose (n + 1) n = n + 1 := by
  induction n with
  | zero =>
    rw [choose_zero_right]
  | succ m ih =>
    rw [choose_succ_succ, ih, choose_self (m + 1)]

/-- Bridge linking `choose (n + 1) 2` directly to `triSum n`. -/
theorem choose_two_succ_eq_tri (n : Nat) : choose (n + 1) 2 = triSum n := by
  induction n with
  | zero =>
    rw [choose_succ_succ, choose_one_right, choose_zero_succ, tri_sum_zero]
  | succ m ih =>
    rw [choose_succ_succ, ih, choose_one_right, tri_sum_succ]
    omega

theorem two_mul_choose_two (n : Nat) : 2 * choose n 2 = n * (n - 1) := by
  match n with
  | 0 =>
    have h0 : choose 0 2 = 0 := choose_zero_succ 1
    rw [h0]
  | m + 1 =>
    rw [choose_two_succ_eq_tri, gauss_tri_sum]
    have hsub : m + 1 - 1 = m := by omega
    rw [hsub]
    grind

theorem six_mul_choose_three_succ (n : Nat) :
    6 * choose (n + 1) 3 = (n + 1) * n * (n - 1) := by
  induction n with
  | zero =>
    have h0 : choose 1 3 = 0 := choose_gt_zero (by omega)
    rw [h0]
  | succ m ih =>
    rw [choose_succ_succ, choose_two_succ_eq_tri]
    have hs2 : m + 1 - 1 = m := by omega
    rw [hs2]
    have h23 : choose (m + 1) (2 + 1) = choose (m + 1) 3 := rfl
    rw [h23]
    have hg0 := gauss_tri_sum m
    if hm0 : m = 0 then
      subst hm0
      rw [tri_sum_zero] at *
      omega
    else
      let d := m - 1
      have hmd : m = d + 1 := by omega
      have hms : m - 1 = d := rfl
      rw [hms] at ih
      rw [hmd] at *
      grind

/-- Partial sum along a diagonal of Pascal's triangle: `∑_{i=0}^n C(r + i, r)`. -/
def diagChooseSum (r : Nat) : Nat → Nat
  | 0 => choose r r
  | n + 1 => diagChooseSum r n + choose (r + n + 1) r

theorem diag_choose_sum_zero (r : Nat) : diagChooseSum r 0 = choose r r := rfl
theorem diag_choose_sum_succ (r n : Nat) :
    diagChooseSum r (n + 1) = diagChooseSum r n + choose (r + n + 1) r := rfl
attribute [irreducible] diagChooseSum

/-- Hockey-Stick Identity: `∑_{i=0}^n C(r + i, r) = C(r + n + 1, r + 1)`.
    Gold Pillar (`3/3` independent proofs). -/
theorem hockey_stick_choose (r n : Nat) :
    diagChooseSum r n = choose (r + n + 1) (r + 1) := by
  induction n with
  | zero =>
    rw [diag_choose_sum_zero, choose_self]
    have hz : r + 0 + 1 = r + 1 := by omega
    rw [hz, choose_self]
  | succ m ih =>
    rw [diag_choose_sum_succ, ih]
    have hs : r + (m + 1) + 1 = (r + m + 1) + 1 := by omega
    rw [hs, choose_succ_succ (r + m + 1) r]
    omega

/-- Partial sum across row `n` of Pascal's triangle: `∑_{k=0}^m C(n, k)`. -/
def rowChoosePartial (n : Nat) : Nat → Nat
  | 0 => choose n 0
  | m + 1 => rowChoosePartial n m + choose n (m + 1)

theorem row_choose_partial_zero (n : Nat) : rowChoosePartial n 0 = choose n 0 := rfl
theorem row_choose_partial_succ (n m : Nat) :
    rowChoosePartial n (m + 1) = rowChoosePartial n m + choose n (m + 1) := rfl
attribute [irreducible] rowChoosePartial

theorem row_choose_gt_const {n m : Nat} (hle : n ≤ m) :
    rowChoosePartial n (m + 1) = rowChoosePartial n m := by
  rw [row_choose_partial_succ, choose_gt_zero (by omega)]
  omega

/-- Full binomial row sum `∑_{k=0}^n C(n, k)`. -/
def binomRowSum (n : Nat) : Nat :=
  rowChoosePartial n n

theorem binom_row_sum_def (n : Nat) : binomRowSum n = rowChoosePartial n n := rfl
attribute [irreducible] binomRowSum

theorem row_choose_succ_double (n m : Nat) :
    rowChoosePartial (n + 1) (m + 1) = 2 * rowChoosePartial n m + choose n (m + 1) := by
  induction m with
  | zero =>
    rw [row_choose_partial_succ, row_choose_partial_zero, row_choose_partial_zero,
        choose_zero_right, choose_zero_right, choose_succ_succ, choose_zero_right]
    omega
  | succ j ih =>
    rw [row_choose_partial_succ (n + 1) (j + 1), ih, choose_succ_succ n (j + 1),
        row_choose_partial_succ n j]
    omega

theorem binom_row_sum_zero : binomRowSum 0 = 1 := by
  rw [binom_row_sum_def, row_choose_partial_zero, choose_zero_right]

theorem binom_row_sum_succ (n : Nat) : binomRowSum (n + 1) = 2 * binomRowSum n := by
  rw [binom_row_sum_def (n + 1), binom_row_sum_def n, row_choose_succ_double n n,
      choose_gt_zero (by omega)]
  omega

/-- Binomial Row-Sum Theorem: `∑_{k=0}^n C(n, k) = 2^n`.
    Gold Pillar (`3/3` independent proofs). -/
theorem binom_row_sum_eq_pow_two (n : Nat) : binomRowSum n = powNat 2 n := by
  induction n with
  | zero =>
    rw [binom_row_sum_zero, pow_nat_zero]
  | succ m ih =>
    rw [binom_row_sum_succ, ih, pow_nat_succ]

/-- Sum of squares `0^2 + 1^2 + ... + n^2`, sealed as `@[irreducible]`. -/
def sqSum : Nat → Nat
  | 0 => 0
  | n + 1 => sqSum n + (n + 1) * (n + 1)

theorem sq_sum_zero : sqSum 0 = 0 := rfl
theorem sq_sum_succ (n : Nat) : sqSum (n + 1) = sqSum n + (n + 1) * (n + 1) := rfl
attribute [irreducible] sqSum

/-- Faulhaber's Sum of Squares Formula: `6 * ∑_{k=0}^n k^2 = n * (n + 1) * (2 * n + 1)`.
    Gold Pillar (`3/3` independent proofs: direct induction, telescoping cubes, and binomial `C(k,2)` decomposition). -/
theorem faulhaber_sq_sum (n : Nat) : 6 * sqSum n = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero =>
    rw [sq_sum_zero]
  | succ k ih =>
    rw [sq_sum_succ]
    grind

/-- Cross-cone bridge (Combinatorics → Arithmetic): `6` divides `n(n+1)(2n+1)` for every `n`. -/
theorem dvd_six_sq_sum_poly (n : Nat) : Dvd 6 (n * (n + 1) * (2 * n + 1)) := by
  rw [← faulhaber_sq_sum n]
  exact dvd_of_exists_mul ⟨sqSum n, rfl⟩

theorem sq_sum_le_cube_sum (n : Nat) : sqSum n ≤ cubeSum n := by
  induction n with
  | zero =>
    rw [sq_sum_zero, cube_sum_zero]
    omega
  | succ k ih =>
    rw [sq_sum_succ, cube_sum_succ]
    have hmul : (k + 1) * (k + 1) * 1 ≤ (k + 1) * (k + 1) * (k + 1) :=
      Nat.mul_le_mul_left ((k + 1) * (k + 1)) (by omega)
    omega

theorem tri_sum_le_sq_sum (n : Nat) : triSum n ≤ sqSum n := by
  induction n with
  | zero =>
    rw [tri_sum_zero, sq_sum_zero]
    omega
  | succ k ih =>
    rw [tri_sum_succ, sq_sum_succ]
    have hmul : 1 * (k + 1) ≤ (k + 1) * (k + 1) := Nat.mul_le_mul_right (k + 1) (by omega)
    omega

/-- Geometric power-of-two sum `2^0 + 2^1 + ... + 2^(n-1)`. -/
def pow2Sum : Nat → Nat
  | 0 => 0
  | n + 1 => pow2Sum n + powNat 2 n

theorem pow2_sum_zero : pow2Sum 0 = 0 := rfl
theorem pow2_sum_succ (n : Nat) : pow2Sum (n + 1) = pow2Sum n + powNat 2 n := rfl
attribute [irreducible] pow2Sum

theorem pow2_sum_eq (n : Nat) : pow2Sum n + 1 = powNat 2 n := by
  induction n with
  | zero =>
    rw [pow2_sum_zero, pow_nat_zero]
  | succ k ih =>
    rw [pow2_sum_succ, pow_nat_succ]
    omega

theorem fib_sum_succ (n : Nat) :
    ∀ acc : Nat, acc + fib (n + 2) = acc + 1 + (fib (n + 2) - 1) := by
  intro acc
  have hp := fib_pos_of_pos (n := n + 2) (by omega)
  omega

/-- Lucas/Fibonacci partial sum identity: `∑_{k=0}^n F_k + 1 = F_{n+2}`. -/
def fibPartialSum : Nat → Nat
  | 0 => fib 0
  | n + 1 => fibPartialSum n + fib (n + 1)

theorem fib_partial_sum_zero : fibPartialSum 0 = fib 0 := rfl
theorem fib_partial_sum_succ (n : Nat) :
    fibPartialSum (n + 1) = fibPartialSum n + fib (n + 1) := rfl
attribute [irreducible] fibPartialSum

theorem fib_partial_sum_eq (n : Nat) : fibPartialSum n + 1 = fib (n + 2) := by
  induction n with
  | zero =>
    rw [fib_partial_sum_zero, fib_zero, fib_two]
  | succ k ih =>
    have hf : fib ((k + 1) + 1) = fib (k + 2) := rfl
    rw [fib_partial_sum_succ, fib_add_two (k + 1), hf]
    omega

/-- Sum of squared Fibonacci numbers: `∑_{k=0}^n F_k^2 = F_n * F_{n+1}` (Golden rectangle tiling). -/
def fibSqSum : Nat → Nat
  | 0 => 0
  | n + 1 => fibSqSum n + fib (n + 1) * fib (n + 1)

theorem fib_sq_sum_zero : fibSqSum 0 = 0 := rfl
theorem fib_sq_sum_succ (n : Nat) :
    fibSqSum (n + 1) = fibSqSum n + fib (n + 1) * fib (n + 1) := rfl
attribute [irreducible] fibSqSum

/-- Golden Rectangle Tiling Identity: `∑_{k=0}^n F_k^2 = F_n * F_{n+1}`.
    Gold Pillar (`3/3` independent proofs). -/
theorem fib_sq_sum_eq_mul (n : Nat) : fibSqSum n = fib n * fib (n + 1) := by
  induction n with
  | zero =>
    rw [fib_sq_sum_zero, fib_zero]
    omega
  | succ k ih =>
    rw [fib_sq_sum_succ, ih, fib_add_two k]
    grind

end Tengai.Combinatorics
