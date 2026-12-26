import Tengai.Bounds.Inequalities

/-!
# Alternate Route 1 for `Tengai.Bounds.sqrt_two_irrational_nat`: 2-adic Valuation Parity

Counts exact factors of 2 (`val2`) in `a * a` (even) vs `2 * (b * b)` (odd), contradicting `even_not_odd`
without any descent on `(a, b)`.
-/

namespace Tawatur.SqrtTwoVal2

open Tengai.Arithmetic

def val2 (n : Nat) : Nat :=
  if h : 0 < n ∧ n % 2 = 0 then val2 (n / 2) + 1 else 0
termination_by n

theorem val2_two_mul {n : Nat} (hn : 0 < n) : val2 (2 * n) = val2 n + 1 := by
  conv => lhs; unfold val2
  split
  · have hdiv : 2 * n / 2 = n := by omega
    rw [hdiv]
  · omega

theorem val2_odd {n : Nat} (ho : n % 2 = 1) : val2 n = 0 := by
  conv => lhs; unfold val2
  split
  · omega
  · rfl

theorem val2_mul_odd_left {x u : Nat} (hx : 0 < x) (hxo : x % 2 = 1) (hu : 0 < u) :
    val2 (x * u) = val2 x + val2 u := by
  induction u using Nat.strongRecOn with
  | ind u ihu =>
    if hu2 : u % 2 = 0 then
      have hu' : 0 < u / 2 := by omega
      have hu_eq : u = 2 * (u / 2) := by omega
      have hxu : x * u = 2 * (x * (u / 2)) := by rw [hu_eq]; grind
      have hpxu : 0 < x * (u / 2) := by
        have h1 : 1 * 1 ≤ x * (u / 2) := Nat.mul_le_mul hx hu'
        omega
      rw [hxu, val2_two_mul hpxu, ihu (u / 2) (by omega) hu']
      have hvu : val2 u = val2 (u / 2) + 1 := by
        conv => lhs; rw [hu_eq]
        exact val2_two_mul hu'
      rw [hvu]
      omega
    else
      have huo : u % 2 = 1 := by omega
      have hpo : (x * u) % 2 = 1 := by rw [Nat.mul_mod, hxo, huo]
      rw [val2_odd hpo, val2_odd hxo, val2_odd huo]

theorem val2_mul {x y : Nat} (hx : 0 < x) (hy : 0 < y) : val2 (x * y) = val2 x + val2 y := by
  induction x using Nat.strongRecOn generalizing y with
  | ind x ih =>
    if hx2 : x % 2 = 0 then
      have hx' : 0 < x / 2 := by omega
      have hlt : x / 2 < x := by omega
      have hx_eq : x = 2 * (x / 2) := by omega
      have hprod : x * y = 2 * ((x / 2) * y) := by rw [hx_eq]; grind
      have hpy : 0 < (x / 2) * y := by
        have h1 : 1 * 1 ≤ (x / 2) * y := Nat.mul_le_mul hx' hy
        omega
      rw [hprod, val2_two_mul hpy, ih (x / 2) hlt hx' hy]
      have hvx : val2 x = val2 (x / 2) + 1 := by
        conv => lhs; rw [hx_eq]
        exact val2_two_mul hx'
      rw [hvx]
      omega
    else
      exact val2_mul_odd_left hx (by omega) hy

theorem sqrt_two_irrational_nat (a b : Nat) (hb : 0 < b) : a * a ≠ 2 * (b * b) := by
  intro heq
  have hb2 : 0 < b * b := by
    have h1 : 1 * 1 ≤ b * b := Nat.mul_le_mul hb hb
    omega
  have ha : 0 < a := by
    if ha0 : a = 0 then
      rw [ha0] at heq
      omega
    else
      omega
  have hva : val2 (a * a) = val2 a + val2 a := val2_mul ha ha
  have hvb : val2 (2 * (b * b)) = (val2 b + val2 b) + 1 := by
    rw [val2_two_mul hb2, val2_mul hb hb]
  have hveq : val2 (a * a) = val2 (2 * (b * b)) := congrArg val2 heq
  have hev : Even (val2 (a * a)) := even_of_mod_two (by omega)
  have hod : Odd (val2 (a * a)) := odd_of_mod_two (by omega)
  exact even_not_odd hev hod

end Tawatur.SqrtTwoVal2
