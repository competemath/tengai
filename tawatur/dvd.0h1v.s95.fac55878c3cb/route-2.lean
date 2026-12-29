import Tengai.Arithmetic.Divisibility

namespace Tawatur.ThreeConsecDivAlg

open Tengai.Arithmetic

theorem one_factor_div_three (n : Nat) :
    Dvd 3 n ∨ Dvd 3 (n + 1) ∨ Dvd 3 (n + 2) := by
  have hdiv := Nat.div_add_mod n 3
  have hlt : n % 3 < 3 := Nat.mod_lt n (by omega)
  if h0 : n % 3 = 0 then
    exact Or.inl (dvd_of_mod_zero h0)
  else if h1 : n % 3 = 1 then
    right; right
    apply dvd_of_mod_zero
    have he : n + 2 = 3 * (n / 3 + 1) := by omega
    rw [he, Nat.mul_mod_right]
  else
    right; left
    apply dvd_of_mod_zero
    have he : n + 1 = 3 * (n / 3 + 1) := by omega
    rw [he, Nat.mul_mod_right]

theorem lift_dvd_triple {a b c : Nat} (h : Dvd 3 a ∨ Dvd 3 b ∨ Dvd 3 c) :
    Dvd 3 (a * b * c) := by
  rcases h with ha | hb | hc
  · exact dvd_mul_right (dvd_mul_right ha)
  · exact dvd_mul_right (dvd_mul_left hb)
  · exact dvd_mul_left hc

theorem dvd_three_consec_prod (n : Nat) : Dvd 3 (n * (n + 1) * (n + 2)) :=
  lift_dvd_triple (one_factor_div_three n)

end Tawatur.ThreeConsecDivAlg
