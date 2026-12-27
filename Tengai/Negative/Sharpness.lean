import Tengai.Arithmetic.Primes
import Tengai.Combinatorics.Counting
import Tengai.Algebra.Gaussian
import Tengai.Bounds.Inequalities

/-!
# Tengai.Negative.Sharpness

First-class verified counterexamples and hypothesis-sharpness witnesses (`Tengai.Negative.*`).
Read on demand by `#tengai_disprove` and automatically after positive proof search fails in `by tengai`,
so false generalizations are refuted with kernel-checked `¬ Goal` proofs without slowing down true steps.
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

end Tengai.Negative
