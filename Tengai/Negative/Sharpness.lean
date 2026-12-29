import Tengai.Arithmetic.Primes
import Tengai.Arithmetic.Modular
import Tengai.Combinatorics.Counting
import Tengai.Algebra.Gaussian
import Tengai.Algebra.Quaternions
import Tengai.Algebra.Matrices2
import Tengai.Bounds.Inequalities
import Tengai.Bounds.HigherNorms
import Tengai.Bounds.DiscreteGronwall

/-!
# Tengai.Negative.Sharpness

Core pure-mathematical verified counterexamples and hypothesis-sharpness witnesses
(`Arithmetic`, `Combinatorics`, `Algebra`, `Bounds.Inequalities`, `Bounds.HigherNorms`).
Zero `Geometry`, `Robotics`, or `Physics` imports, so `Tengai.Modes.Core` and
`Tengai.Modes.DiscreteAlgebra` carry full pure-math counterexample refutation with zero
specialist cone overhead.
-/

namespace Tengai.Negative

open Tengai.Arithmetic
open Tengai.Combinatorics
open Tengai.Algebra
open Tengai.Bounds

/-- Witness `n = 6`: `6 ≢ 3 (mod 4)`, yet `6` is not a sum of two squares (`3 ∣ 6` but `9 ∤ 6`). -/
theorem cx_not_sum_two_sq_six : ¬ ModEq 4 6 3 ∧ ¬ SumTwoSq 6 := by
  refine ⟨?_, ?_⟩
  · intro hm
    have e := mod_eq_val hm
    omega
  · intro hs
    have hd9 : Dvd 9 6 := sum_two_sq_dvd_three_imp_dvd_nine hs (dvd_of_mod_zero rfl)
    have e := dvd_mod_zero hd9
    omega

/-- Witness `n = 2`: `2 = 1^2 + 1^2` is `SumTwoSq`, yet `2 ≡ 2 (mod 4)` is not `DiffTwoSq`. -/
theorem cx_sum_two_sq_not_diff_two_sq_two : SumTwoSq 2 ∧ ¬ DiffTwoSq 2 :=
  ⟨sum_two_sq_two, fun hd => diff_two_sq_not_mod_four_two hd (mod_eq_refl 4 2)⟩

/-- Witness `d = 4, a = 2, b = 2`: a composite divisor can divide `a * b` without dividing `a` or `b`. -/
theorem cx_composite_dvd_mul_not_factor :
    2 ≤ 4 ∧ Dvd 4 (2 * 2) ∧ ¬ (Dvd 4 2 ∨ Dvd 4 2) := by
  refine ⟨by omega, dvd_of_mod_zero rfl, ?_⟩
  intro h
  have hnd : ¬ Dvd 4 2 := fun hd => by
    have e := dvd_mod_zero hd
    omega
  exact h.elim hnd hnd

/-- Witness `p = 2`: `2` is prime and even, refuting the false claim that every prime is odd. -/
theorem cx_even_prime_two : IsPrime 2 ∧ ¬ Odd 2 :=
  ⟨is_prime_two, fun ho => even_not_odd even_two ho⟩

/-- Witness `t = 1, f = 1`: an involution on an odd set has odd (not even) fixed-point count. -/
theorem cx_involution_odd_not_even_fixed : InvolFixedMod2 1 1 ∧ Odd 1 ∧ ¬ Dvd 2 1 :=
  ⟨invol_fixed_refl 1, odd_one, fun hd => by have e := dvd_mod_zero hd; omega⟩

/-- Witness `(4, 1, 0)`: discrete convexity (`SecantBound`) does not imply monotonicity. -/
theorem cx_secant_not_monotone :
    (0 : Int) ≤ 4 ∧ (0 : Int) ≤ 1 ∧ (0 : Int) ≤ 0 ∧ SecantBound 4 1 0 ∧ ¬ ((1 : Int) ≤ 0) :=
  ⟨by omega, by omega, by omega, secant_intro (by omega), by omega⟩

/-- Quaternions are non-commutative: `i * j = k ≠ -k = j * i`. -/
theorem cx_quat_mul_noncommutative : mulQ unitIQ unitJQ ≠ mulQ unitJQ unitIQ := by
  intro heq
  rw [mul_q_def, mul_q_def, unit_iq_def, unit_jq_def] at heq
  have hz := congrArg Quat.z heq
  dsimp only at hz
  omega

/-- `2x2` integer matrix multiplication is non-commutative. -/
theorem cx_mat2_mul_noncommutative :
    mulM2 ⟨1, 1, 0, 1⟩ ⟨1, 0, 1, 1⟩ ≠ mulM2 ⟨1, 0, 1, 1⟩ ⟨1, 1, 0, 1⟩ := by
  intro heq
  rw [mul_m2_def, mul_m2_def] at heq
  have ha := congrArg Mat2.a heq
  dsimp only at ha
  omega

/-- `n = 3` is a sum of four squares (`1^2 + 1^2 + 1^2 + 0^2`), yet NOT a sum of two squares (`3 ≡ 3 mod 4`). -/
theorem cx_sum_four_sq_not_sum_two_sq_three : SumFourSq 3 ∧ ¬ SumTwoSq 3 := by
  refine ⟨sum_two_sq_add_to_four (sum_two_sq_intro 1 1) (sum_two_sq_intro 1 0), ?_⟩
  intro hs2
  exact sum_two_sq_not_mod_four_three hs2 (mod_eq_refl 4 3)

/-- `n = 7` is a sum of four squares (`2^2 + 1^2 + 1^2 + 1^2`), yet obstructed from three squares by mod 8. -/
theorem cx_seven_four_sq_not_three_sq :
    SumFourSq 7 ∧ ∀ a b c : Nat, a * a + b * b + c * c ≠ 7 := by
  refine ⟨sum_two_sq_add_to_four (sum_two_sq_intro 2 1) (sum_two_sq_intro 1 1), ?_⟩
  intro a b c heq
  have hmod := not_three_sq_mod_eight_seven a b c
  rw [heq] at hmod
  exact hmod rfl

/-- `a^2 ≡ 1 (mod 8)` holds for odd `a`, NOT mod 16 (`3^2 = 9 ≢ 1 mod 16`). -/
theorem cx_odd_sq_not_mod_sixteen_one : Odd 3 ∧ ¬ ModEq 16 (3 * 3) 1 := by
  refine ⟨odd_of_mod_two rfl, ?_⟩
  intro hm
  have e := mod_eq_val hm
  omega

/-- Converse of Fermat's Little Theorem mod 3 fails on composites: `4^3 ≡ 4 (mod 3)` even though `¬ IsPrime 4`. -/
theorem cx_fermat_cube_converse_composite_four : ModEq 3 (4 * 4 * 4) 4 ∧ ¬ IsPrime 4 :=
  ⟨fermat_cube_mod_three 4, not_is_prime_four⟩

/-- Rearrangement inequality fails if sequences are anti-sorted (`1 ≤ 2`, `2 > 1`). -/
theorem cx_rearrangement_antisorted_fails :
    (1 : Int) ≤ 2 ∧ ¬ ((1 : Int) * 1 + 2 * 2 ≤ 1 * 2 + 2 * 1) :=
  ⟨by omega, by omega⟩

/-- Bernoulli's inequality `1 + n x ≤ (1 + x)^n` fails below `-1` (`x = -4, n = 3`: `-11 > -27`). -/
theorem cx_bernoulli_below_minus_one_fails :
    ¬ ((1 : Int) + (3 : Int) * (-4) ≤ powInt (1 + (-4)) 3) := by
  rw [pow_int_succ, pow_int_succ, pow_int_succ, pow_int_zero]
  omega

end Tengai.Negative
