import Tengai.Arithmetic.Divisibility

/-!
# Tengai.Combinatorics.Sums

Canonical finite-sum nouns (`triSum`, `oddSum`, `cubeSum`, `teleDiffSum`) and landmark closed forms:
- Gauss's triangular sum (`gauss_tri_sum`, distilled from `Tengoku v2.0.0` `mathlib-algebra:sum_range_id_mul_two` + `Tenro/Seed/Gauss.lean`)
- Sum of first `n` odd numbers (`sum_first_odds`, Gold Pillar `3/3` with Gauss bridge from `Tenro/Bridge/GaussOdd.lean` & telescoping)
- Nicomachus's sum of cubes (`nicomachus_cube_sum`, Pillar `2/3`, distilled from `Tengoku v2.0.0` `compfiles:nicomachus`)
- Cross-cone Arithmetic × Combinatorics divisibility bridges (`tri_odd_dvd`, `tri_even_dvd_succ`).
-/

namespace Tengai.Combinatorics

open Tengai.Arithmetic

/-- Triangular sum `0 + 1 + ... + n`. -/
def triSum : Nat → Nat
  | 0 => 0
  | n + 1 => triSum n + (n + 1)

theorem tri_sum_zero : triSum 0 = 0 := rfl
theorem tri_sum_succ (n : Nat) : triSum (n + 1) = triSum n + (n + 1) := rfl
attribute [irreducible] triSum

/-- Sum of the first `n` odd naturals `1 + 3 + ... + (2n - 1)`. -/
def oddSum : Nat → Nat
  | 0 => 0
  | n + 1 => oddSum n + (2 * n + 1)

theorem odd_sum_zero : oddSum 0 = 0 := rfl
theorem odd_sum_succ (n : Nat) : oddSum (n + 1) = oddSum n + (2 * n + 1) := rfl
attribute [irreducible] oddSum

/-- Sum of the first `n` cubes `0^3 + 1^3 + ... + n^3`. -/
def cubeSum : Nat → Nat
  | 0 => 0
  | n + 1 => cubeSum n + (n + 1) * (n + 1) * (n + 1)

theorem cube_sum_zero : cubeSum 0 = 0 := rfl
theorem cube_sum_succ (n : Nat) : cubeSum (n + 1) = cubeSum n + (n + 1) * (n + 1) * (n + 1) := rfl
attribute [irreducible] cubeSum

/-- General telescoping sum of forward differences `(f (k + 1) - f k)` for `k = 0 .. n - 1`. -/
def teleDiffSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => teleDiffSum f n + (f (n + 1) - f n)

theorem tele_diff_sum_zero (f : Nat → Nat) : teleDiffSum f 0 = 0 := rfl
theorem tele_diff_sum_succ (f : Nat → Nat) (n : Nat) :
    teleDiffSum f (n + 1) = teleDiffSum f n + (f (n + 1) - f n) := rfl
attribute [irreducible] teleDiffSum

/-- Telescoping cancellation theorem for monotone `Nat` sequences. -/
theorem tele_diff_sum_eq (f : Nat → Nat) (hmono : ∀ k : Nat, f k ≤ f (k + 1)) (n : Nat) :
    teleDiffSum f n + f 0 = f n := by
  induction n with
  | zero =>
    rw [tele_diff_sum_zero]
    omega
  | succ k ih =>
    rw [tele_diff_sum_succ]
    have hstep := hmono k
    omega

/-- Gauss's triangular sum formula: `2 * triSum n = n * (n + 1)`.
    Distilled from `Tengoku v2.0.0` (`mathlib-algebra:sum_range_id_mul_two`) and `Tenro/Seed/Gauss.lean`. -/
theorem gauss_tri_sum (n : Nat) : 2 * triSum n = n * (n + 1) := by
  induction n with
  | zero =>
    rw [tri_sum_zero]
  | succ k ih =>
    rw [tri_sum_succ]
    grind

/-- Sum of two consecutive triangular numbers is a perfect square. -/
theorem tri_consec_sum_eq_sq (n : Nat) : triSum n + triSum (n + 1) = (n + 1) * (n + 1) := by
  have h1 := gauss_tri_sum n
  have h2 := gauss_tri_sum (n + 1)
  grind

/-- Bridge linking `oddSum` to `triSum` (`Tenro/Bridge/GaussOdd.lean` distillation). -/
theorem odd_sum_eq_two_tri_add (n : Nat) : oddSum (n + 1) = 2 * triSum n + (n + 1) := by
  induction n with
  | zero =>
    rw [odd_sum_succ, odd_sum_zero, tri_sum_zero]
  | succ k ih =>
    rw [odd_sum_succ, ih, tri_sum_succ]
    omega

/-- Sum of the first `n` odd numbers equals `n^2` (Primary proof: direct induction).
    Gold Pillar (`3/3` independent proofs with Gauss's sum bridge and telescoping squares in `tawatur/`). -/
theorem sum_first_odds (n : Nat) : oddSum n = n * n := by
  induction n with
  | zero =>
    rw [odd_sum_zero]
  | succ k ih =>
    rw [odd_sum_succ, ih]
    grind

/-- Algebraic difference between consecutive squared triangular numbers equals `(n + 1)^3`. -/
theorem tri_sq_diff_eq_cube (n : Nat) :
    triSum (n + 1) * triSum (n + 1) = triSum n * triSum n + (n + 1) * (n + 1) * (n + 1) := by
  have h1 := gauss_tri_sum n
  have h2 := gauss_tri_sum (n + 1)
  have h4 : 4 * (triSum (n + 1) * triSum (n + 1)) =
      4 * (triSum n * triSum n + (n + 1) * (n + 1) * (n + 1)) := by
    have ha : 4 * (triSum (n + 1) * triSum (n + 1)) = (2 * triSum (n + 1)) * (2 * triSum (n + 1)) := by grind
    have hb : 4 * (triSum n * triSum n) = (2 * triSum n) * (2 * triSum n) := by grind
    rw [ha, h2]
    grind
  omega

/-- Nicomachus's Theorem: `∑_{k=0}^n k^3 = (∑_{k=0}^n k)^2` (Primary proof: direct induction via Gauss).
    Pillar (`2/3` verified with telescoping route in `tawatur/`; 3rd proof encouraged for Gold Pillar).
    Distilled from `Tengoku v2.0.0` (`compfiles:nicomachus`, `prove2me-040:Nicomachuss_Theorem`). -/
theorem nicomachus_cube_sum (n : Nat) : cubeSum n = triSum n * triSum n := by
  induction n with
  | zero =>
    rw [cube_sum_zero, tri_sum_zero]
  | succ k ih =>
    rw [cube_sum_succ, ih, tri_sq_diff_eq_cube]

/-- Cross-cone bridge (Arithmetic × Combinatorics): when `n` is odd, `n` divides `triSum n`. -/
theorem tri_odd_dvd {n : Nat} (ho : Odd n) : Dvd n (triSum n) := by
  have eg := gauss_tri_sum n
  have eo := odd_mod_two ho
  have hev : Even (n + 1) := even_of_mod_two (by omega)
  obtain ⟨k, hk⟩ := even_exists_double hev
  have ht : triSum n = n * k := by grind
  rw [ht]
  exact dvd_of_exists_mul ⟨k, rfl⟩

/-- Cross-cone bridge (Arithmetic × Combinatorics): when `n` is even, `n + 1` divides `triSum n`. -/
theorem tri_even_dvd_succ {n : Nat} (he : Even n) : Dvd (n + 1) (triSum n) := by
  have eg := gauss_tri_sum n
  obtain ⟨k, hk⟩ := even_exists_double he
  have ht : triSum n = (n + 1) * k := by grind
  rw [ht]
  exact dvd_of_exists_mul ⟨k, rfl⟩

end Tengai.Combinatorics
