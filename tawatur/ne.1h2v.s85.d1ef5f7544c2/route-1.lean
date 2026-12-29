import Tengai.Arithmetic.Divisibility

namespace Tawatur.Sqrt3CoprimeMod3

open Tengai.Arithmetic

theorem mod_three_zero_imp_nat_dvd (u : Nat) (h : (u * u) % 3 = 0) : 3 ∣ u := by
  rcases sq_mod_three_cases u with h0 | h1
  · have hr : u % 3 < 3 := Nat.mod_lt u (by omega)
    have hm : (u * u) % 3 = ((u % 3) * (u % 3)) % 3 := Nat.mul_mod u u 3
    if hr0 : u % 3 = 0 then
      exact Nat.dvd_of_mod_eq_zero hr0
    else if hr1 : u % 3 = 1 then
      rw [hr1] at hm; omega
    else
      have hr2 : u % 3 = 2 := by omega
      rw [hr2] at hm; omega
  · omega

theorem coprime_no_sq_eq_three_sq {u v : Nat} (hg : Nat.gcd u v = 1) :
    u * u ≠ 3 * (v * v) := by
  intro heq
  have hmod : (u * u) % 3 = 0 := by rw [heq, Nat.mul_mod_right]
  have du : 3 ∣ u := mod_three_zero_imp_nat_dvd u hmod
  obtain ⟨k, hk⟩ := du
  rw [hk] at heq
  have hv2 : v * v = 3 * (k * k) := by
    have h9 : (3 * k) * (3 * k) = 3 * (3 * (k * k)) := by grind
    omega
  have dv : 3 ∣ v := mod_three_zero_imp_nat_dvd v (by rw [hv2, Nat.mul_mod_right])
  have dg : 3 ∣ Nat.gcd u v := Nat.dvd_gcd ⟨k, hk⟩ dv
  rw [hg] at dg
  obtain ⟨m, hm⟩ := dg
  omega

theorem sqrt_three_irrational_nat (a b : Nat) (hb : 0 < b) : a * a ≠ 3 * (b * b) := by
  intro heq
  let g := Nat.gcd a b
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right a hb
  obtain ⟨u, hu⟩ := Nat.gcd_dvd_left a b
  obtain ⟨v, hv⟩ := Nat.gcd_dvd_right a b
  have hcop : Nat.gcd u v = 1 := by
    have hmul : Nat.gcd (g * u) (g * v) = g * Nat.gcd u v := Nat.gcd_mul_left g u v
    rw [← hu, ← hv] at hmul
    have hg1 : g * 1 = g * Nat.gcd u v := by omega
    exact Nat.eq_of_mul_eq_mul_left hg_pos hg1.symm
  have hu2 : (g * g) * (u * u) = (g * g) * (3 * (v * v)) := by
    have lhs : (g * u) * (g * u) = (g * g) * (u * u) := by grind
    have rhs : 3 * ((g * v) * (g * v)) = (g * g) * (3 * (v * v)) := by grind
    rw [← lhs, ← rhs, ← hu, ← hv, heq]
  have huv : u * u = 3 * (v * v) := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hg_pos hg_pos) hu2
  exact coprime_no_sq_eq_three_sq hcop huv

end Tawatur.Sqrt3CoprimeMod3
