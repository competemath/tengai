import Tengai.Arithmetic.Divisibility
import Tengai.Combinatorics.Sums

/-!
# Tengai.Algebra.Gaussian

Gaussian integers (`GaussianInt`, `mulGI`, `conjGI`, `NormGI`), Brahmagupta-Fibonacci norm multiplicativity,
sums of two/four squares (`SumTwoSq`, `SumFourSq`), differences of two squares (`DiffTwoSq`), and
cross-cone bridges from Combinatorics (`triSum`, `cubeSum`) into quadratic forms.
Distilled from `Tengoku v2.0.0` (`mathlib-algebra:sq_add_sq_mul_sq_add_sq`, `competemath:sum_two_squares_*`).
-/

namespace Tengai.Algebra

open Tengai.Arithmetic
open Tengai.Combinatorics

/-- Gaussian integer `re + im * i`. -/
structure GaussianInt where
  re : Int
  im : Int

/-- Product of two Gaussian integers. -/
def mulGI (z w : GaussianInt) : GaussianInt :=
  ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩

/-- Complex conjugate of a Gaussian integer. -/
def conjGI (z : GaussianInt) : GaussianInt :=
  ⟨z.re, -z.im⟩

theorem mul_gi_re (z w : GaussianInt) : (mulGI z w).re = z.re * w.re - z.im * w.im := rfl
theorem mul_gi_im (z w : GaussianInt) : (mulGI z w).im = z.re * w.im + z.im * w.re := rfl
theorem conj_gi_re (z : GaussianInt) : (conjGI z).re = z.re := rfl
theorem conj_gi_im (z : GaussianInt) : (conjGI z).im = -z.im := rfl

attribute [irreducible] mulGI conjGI

/-- Sealed Gaussian norm predicate: `z.re^2 + z.im^2 = n`. -/
structure NormGI (z : GaussianInt) (n : Nat) : Prop where
  private mk ::
  spec : z.re * z.re + z.im * z.im = (n : Int)

/-- Sealed predicate: `n` is a sum of two natural squares. -/
structure SumTwoSq (n : Nat) : Prop where
  private mk ::
  spec : ∃ a b : Nat, a * a + b * b = n

/-- Sealed predicate: `n` is a sum of four natural squares. -/
structure SumFourSq (n : Nat) : Prop where
  private mk ::
  spec : ∃ a b c d : Nat, a * a + b * b + c * c + d * d = n

/-- Sealed predicate: `n` is a difference of two natural squares `a^2 - b^2`. -/
structure DiffTwoSq (n : Nat) : Prop where
  private mk ::
  spec : ∃ a b : Nat, b ≤ a ∧ a * a - b * b = n

theorem nat_abs_sq_eq (z : Int) : ((z.natAbs * z.natAbs : Nat) : Int) = z * z := by
  cases z with
  | ofNat k => rfl
  | negSucc k =>
    have h1 : Int.negSucc k = -(((k + 1 : Nat) : Int)) := by omega
    change (((k + 1) * (k + 1) : Nat) : Int) = Int.negSucc k * Int.negSucc k
    have h2 : (((k + 1) * (k + 1) : Nat) : Int) = ((k + 1 : Nat) : Int) * ((k + 1 : Nat) : Int) := rfl
    rw [h1, h2]
    grind

theorem norm_gi_of_nat (a b : Nat) : NormGI ⟨(a : Int), (b : Int)⟩ (a * a + b * b) :=
  ⟨by grind⟩

theorem norm_gi_conj {z : GaussianInt} {n : Nat} (h : NormGI z n) : NormGI (conjGI z) n := by
  refine ⟨?_⟩
  rw [conj_gi_re, conj_gi_im]
  have e := h.spec
  grind

/-- Multiplicativity of Gaussian integer norm (Brahmagupta-Fibonacci identity).
    Distilled from `Tengoku v2.0.0` (`mathlib-algebra:sq_add_sq_mul_sq_add_sq`). -/
theorem norm_mul_gi {z w : GaussianInt} {m n : Nat} (hz : NormGI z m) (hw : NormGI w n) :
    NormGI (mulGI z w) (m * n) := by
  refine ⟨?_⟩
  rw [mul_gi_re, mul_gi_im]
  have ez := hz.spec
  have ew := hw.spec
  grind

theorem sum_two_sq_intro (a b : Nat) : SumTwoSq (a * a + b * b) :=
  ⟨⟨a, b, rfl⟩⟩

theorem sum_two_sq_zero : SumTwoSq 0 :=
  ⟨⟨0, 0, rfl⟩⟩

theorem sum_two_sq_one : SumTwoSq 1 :=
  ⟨⟨1, 0, rfl⟩⟩

theorem sum_two_sq_two : SumTwoSq 2 :=
  ⟨⟨1, 1, rfl⟩⟩

theorem sum_two_sq_of_sq (a : Nat) : SumTwoSq (a * a) :=
  ⟨⟨a, 0, by omega⟩⟩

theorem norm_gi_to_sum_two_sq {z : GaussianInt} {n : Nat} (h : NormGI z n) : SumTwoSq n := by
  have e := h.spec
  have hr := nat_abs_sq_eq z.re
  have hi := nat_abs_sq_eq z.im
  exact ⟨⟨z.re.natAbs, z.im.natAbs, by omega⟩⟩

theorem sum_two_sq_to_norm_gi {n : Nat} (h : SumTwoSq n) : ∃ z : GaussianInt, NormGI z n := by
  obtain ⟨a, b, hab⟩ := h.spec
  refine ⟨⟨(a : Int), (b : Int)⟩, ⟨?_⟩⟩
  grind

theorem sum_two_sq_mul {m n : Nat} (hm : SumTwoSq m) (hn : SumTwoSq n) : SumTwoSq (m * n) := by
  obtain ⟨z, hz⟩ := sum_two_sq_to_norm_gi hm
  obtain ⟨w, hw⟩ := sum_two_sq_to_norm_gi hn
  exact norm_gi_to_sum_two_sq (norm_mul_gi hz hw)

theorem sum_two_sq_to_four {n : Nat} (h : SumTwoSq n) : SumFourSq n := by
  obtain ⟨a, b, hab⟩ := h.spec
  exact ⟨⟨a, b, 0, 0, by omega⟩⟩

theorem sum_two_sq_add_to_four {m n : Nat} (hm : SumTwoSq m) (hn : SumTwoSq n) :
    SumFourSq (m + n) := by
  obtain ⟨a, b, hab⟩ := hm.spec
  obtain ⟨c, d, hcd⟩ := hn.spec
  exact ⟨⟨a, b, c, d, by omega⟩⟩

theorem sum_two_sq_double {n : Nat} (hs : SumTwoSq n) : SumTwoSq (2 * n) := by
  obtain ⟨a, b, hab⟩ := hs.spec
  if hle : b ≤ a then
    let d := a - b
    have ha_eq : a = b + d := by omega
    refine ⟨⟨b + b + d, d, ?_⟩⟩
    rw [ha_eq] at hab
    grind
  else
    let d := b - a
    have hb_eq : b = a + d := by omega
    refine ⟨⟨a + a + d, d, ?_⟩⟩
    rw [hb_eq] at hab
    grind

theorem sum_two_sq_even_halve {n : Nat} (hs : SumTwoSq (2 * n)) : SumTwoSq n := by
  obtain ⟨a, b, hab⟩ := hs.spec
  have ha2 := sq_mod_two_eq a
  have hb2 := sq_mod_two_eq b
  have hsum := Nat.add_mod (a * a) (b * b) 2
  have hpar : a % 2 = b % 2 := by omega
  if hle : b ≤ a then
    let v := (a - b) / 2
    have ha_eq : a = b + v + v := by omega
    refine ⟨⟨b + v, v, ?_⟩⟩
    have hid : (b + v + v) * (b + v + v) + b * b = 2 * ((b + v) * (b + v) + v * v) := by grind
    rw [ha_eq] at hab
    omega
  else
    let v := (b - a) / 2
    have hb_eq : b = a + v + v := by omega
    refine ⟨⟨a + v, v, ?_⟩⟩
    have hid : a * a + (a + v + v) * (a + v + v) = 2 * ((a + v) * (a + v) + v * v) := by grind
    rw [hb_eq] at hab
    omega

/-- Modular obstruction: no sum of two squares is congruent to 3 modulo 4. -/
theorem sum_two_sq_not_mod_four_three {n : Nat} (hs : SumTwoSq n) (hm : ModEq 4 n 3) : False := by
  obtain ⟨a, b, hab⟩ := hs.spec
  have em := mod_eq_val hm
  have ha := sq_mod_four_cases a
  have hb := sq_mod_four_cases b
  have hsum := Nat.add_mod (a * a) (b * b) 4
  omega

/-- Descent bridge: if 3 divides a sum of two squares, then 9 divides it. -/
theorem sum_two_sq_dvd_three_imp_dvd_nine {n : Nat} (hs : SumTwoSq n) (hd3 : Dvd 3 n) : Dvd 9 n := by
  obtain ⟨a, b, hab⟩ := hs.spec
  have e3 := dvd_mod_zero hd3
  have ha := sq_mod_three_cases a
  have hb := sq_mod_three_cases b
  have hsum := Nat.add_mod (a * a) (b * b) 3
  have ha0 : a % 3 = 0 := by omega
  have hb0 : b % 3 = 0 := by omega
  obtain ⟨ka, hka⟩ := Nat.dvd_of_mod_eq_zero ha0
  obtain ⟨kb, hkb⟩ := Nat.dvd_of_mod_eq_zero hb0
  refine dvd_of_exists_mul ⟨ka * ka + kb * kb, ?_⟩
  rw [← hab, hka, hkb]
  grind

/-- Gold Pillar (`3/3` independent proofs with `tawatur/`): doubled product of two sums of two squares is a sum of four squares.
    Primary proof lifts through Gaussian integers (`NormGI`, `mulGI`). -/
theorem sum_two_sq_double_mul_to_four {m n : Nat} (hm : SumTwoSq m) (hn : SumTwoSq n) :
    SumFourSq (2 * (m * n)) := by
  obtain ⟨z, hz⟩ := sum_two_sq_to_norm_gi hm
  obtain ⟨w, hw⟩ := sum_two_sq_to_norm_gi hn
  have hzw := norm_mul_gi hz hw
  have hs2 := norm_gi_to_sum_two_sq hzw
  have hd := sum_two_sq_double hs2
  exact sum_two_sq_to_four hd

theorem diff_two_sq_of_odd {n : Nat} (ho : Odd n) : DiffTwoSq n := by
  have e := odd_mod_two ho
  refine ⟨⟨(n + 1) / 2, (n - 1) / 2, by omega, ?_⟩⟩
  have hk : n = 2 * (n / 2) + 1 := by omega
  have h1 : (n + 1) / 2 = n / 2 + 1 := by omega
  have h2 : (n - 1) / 2 = n / 2 := by omega
  rw [h1, h2]
  grind

theorem diff_two_sq_of_dvd_four {n : Nat} (hd : Dvd 4 n) : DiffTwoSq n := by
  obtain ⟨k, hk⟩ := dvd_exists_mul hd
  if h0 : k = 0 then
    rw [h0] at hk
    refine ⟨⟨0, 0, by omega, ?_⟩⟩
    omega
  else
    have hm : k = (k - 1) + 1 := by omega
    rw [hm] at hk
    refine ⟨⟨(k - 1) + 2, k - 1, by omega, ?_⟩⟩
    have hsq : ((k - 1) + 2) * ((k - 1) + 2) = (k - 1) * (k - 1) + 4 * ((k - 1) + 1) := by grind
    omega

theorem diff_two_sq_not_mod_four_two {n : Nat} (hd : DiffTwoSq n) (hm : ModEq 4 n 2) : False := by
  obtain ⟨a, b, hle, hab⟩ := hd.spec
  have em := mod_eq_val hm
  have ha := sq_mod_four_cases a
  have hb := sq_mod_four_cases b
  have hsum : a * a = n + b * b := by omega
  have hnb := Nat.add_mod n (b * b) 4
  omega

/-- Cross-cone bridge (Combinatorics × Algebra): every cube sum is a sum of two squares via Nicomachus. -/
theorem cube_sum_is_sum_two_sq (n : Nat) : SumTwoSq (cubeSum n) := by
  rw [nicomachus_cube_sum n]
  exact sum_two_sq_of_sq (triSum n)

/-- Cross-cone bridge (Combinatorics × Algebra): sum of consecutive triangular numbers is a sum of two squares. -/
theorem tri_consec_is_sum_two_sq (n : Nat) : SumTwoSq (triSum n + triSum (n + 1)) := by
  rw [tri_consec_sum_eq_sq n]
  exact sum_two_sq_of_sq (n + 1)

end Tengai.Algebra
