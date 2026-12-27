import Tengai
import TengaiSolver

/-!
# Concrete Positive & Negative Semantic Sanity Checks for Tengai Core Nouns

Guards against "valid proof of the wrong definition" (Bucket B errors): proves concrete positive
AND negative ground-truth witnesses for every `@[irreducible]` Noun and function in `Tengai`,
plus live nameless `by tengai` cross-cone proving and `#tengai_disprove` counterexample tests.
-/

open Tengai.Arithmetic
open Tengai.Combinatorics
open Tengai.Algebra
open Tengai.Bounds

-- Positive & negative ground-truth checks on Primality
example : IsPrime 2 := is_prime_two
example : IsPrime 3 := is_prime_three
example : ¬ IsPrime 0 := not_is_prime_zero
example : ¬ IsPrime 1 := not_is_prime_one
example : ¬ IsPrime 4 := not_is_prime_four

-- Positive & negative ground-truth checks on Parity & Divisibility
example : Even 0 := even_zero
example : Odd 1 := odd_one
example : ¬ Odd 2 := fun h => even_not_odd even_two h
example : Dvd 3 6 := dvd_of_mod_zero rfl
example : ¬ Dvd 4 6 := fun h => by have e := dvd_mod_zero h; omega

-- Exact evaluation checks on irreducible Combinatorics sequences
example : triSum 4 = 10 := by rw [tri_sum_succ, tri_sum_succ, tri_sum_succ, tri_sum_succ, tri_sum_zero]
example : oddSum 4 = 16 := by rw [sum_first_odds]
example : cubeSum 3 = 36 := by rw [nicomachus_cube_sum, tri_sum_succ, tri_sum_succ, tri_sum_succ, tri_sum_zero]
example : fib 5 = 5 := by rw [fib_add_two 3, fib_add_two 2, fib_three, fib_two]

-- Positive & negative ground-truth checks on Sums / Differences of Squares & Pythagorean Triples
example : SumTwoSq 5 := by have h := sum_two_sq_intro 2 1; exact h
example : ¬ SumTwoSq 3 := fun h => sum_two_sq_not_mod_four_three h (mod_eq_refl 4 3)
example : ¬ SumTwoSq 6 := Tengai.Negative.cx_not_sum_two_sq_six.2
example : DiffTwoSq 5 := diff_two_sq_of_odd (odd_two_mul_add_one 2)
example : ¬ DiffTwoSq 2 := Tengai.Negative.cx_sum_two_sq_not_diff_two_sq_two.2
example : PythagoreanTriple 3 4 5 := pythagorean_intro rfl

-- Live nameless cross-cone synthesis proof via `by tengai` (zero theorem names!)
theorem cross_cone_demo_nameless (z : GaussianInt) (n : Nat) (hz : NormGI z (2 * n)) (hd3 : Dvd 3 n) :
    Dvd 9 (n * 5) := by
  have hs2n : SumTwoSq (2 * n) := by tengai
  have hsn : SumTwoSq n := by tengai
  have hd9 : Dvd 9 n := by tengai
  tengai

-- Live `#tengai_disprove` counterexample verification on `Tengai.Negative.Sharpness`
#tengai_disprove (∀ n : Nat, ¬ ModEq 4 n 3 → SumTwoSq n)
#tengai_disprove (∀ n : Nat, SumTwoSq n → DiffTwoSq n)
#tengai_disprove (∀ p : Nat, IsPrime p → Odd p)
