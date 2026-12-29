import Tengai.Arithmetic.Divisibility

namespace Tawatur.CoprimeMulDvdEuclid

open Tengai.Arithmetic

theorem exact_div_eq {d n : Nat} (hd : Dvd d n) : d * (n / d) = n := by
  have hm := dvd_mod_zero hd
  have hdiv := Nat.div_add_mod n d
  omega

theorem dvd_quotient_step {a b n : Nat} (hc : Coprime a b) (ha : Dvd a n) (hb : Dvd b n) :
    Dvd b (n / a) := by
  have hna := exact_div_eq ha
  have hmb : (a * (n / a)) % b = 0 := by
    rw [hna]
    exact dvd_mod_zero hb
  exact coprime_dvd_of_dvd_mul_left (coprime_comm hc) (dvd_of_mod_zero hmb)

theorem prod_mod_zero {a b k : Nat} : ((a * b) * k) % (a * b) = 0 :=
  Nat.mul_mod_right (a * b) k

theorem coprime_mul_dvd {a b n : Nat} (hc : Coprime a b) (ha : Dvd a n) (hb : Dvd b n) :
    Dvd (a * b) n := by
  have hdq := dvd_quotient_step hc ha hb
  have h1 := exact_div_eq ha
  have h2 := exact_div_eq hdq
  have hcomb : (a * b) * ((n / a) / b) = n := by
    rw [Nat.mul_assoc, h2, h1]
  apply dvd_of_mod_zero
  rw [← hcomb]
  exact prod_mod_zero

end Tawatur.CoprimeMulDvdEuclid
