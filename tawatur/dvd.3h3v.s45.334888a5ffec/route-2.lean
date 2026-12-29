import Tengai.Arithmetic.Divisibility

namespace Tawatur.CoprimeMulDvdModEq

open Tengai.Arithmetic

theorem mod_eq_zero_to_nat_dvd {d n : Nat} (hm : ModEq d n 0) : d ∣ n := by
  have hv := mod_eq_val hm
  rw [Nat.zero_mod] at hv
  exact Nat.dvd_of_mod_eq_zero hv

theorem nat_dvd_to_mod_zero_rel {d n : Nat} (hd : d ∣ n) : ModEq d n 0 := by
  apply mod_eq_of_eq
  rw [Nat.zero_mod]
  exact Nat.mod_eq_zero_of_dvd hd

theorem lcm_coprime_nat_dvd {a b n : Nat} (hc : Coprime a b) (da : a ∣ n) (db : b ∣ n) :
    (a * b) ∣ n :=
  Nat.Coprime.mul_dvd_of_dvd_of_dvd (coprime_gcd_one hc) da db

theorem coprime_mul_dvd {a b n : Nat} (hc : Coprime a b) (ha : Dvd a n) (hb : Dvd b n) :
    Dvd (a * b) n := by
  have ma := mod_eq_zero_to_nat_dvd (dvd_to_mod_eq_zero ha)
  have mb := mod_eq_zero_to_nat_dvd (dvd_to_mod_eq_zero hb)
  have mab := nat_dvd_to_mod_zero_rel (lcm_coprime_nat_dvd hc ma mb)
  exact mod_eq_zero_to_dvd mab

end Tawatur.CoprimeMulDvdModEq
