import Tengai.Arithmetic.Divisibility

namespace Tawatur.CrtEuclidQuotient

open Tengai.Arithmetic

theorem diff_dvd_from_rem {d u v : Nat} (huv : u ≤ v) (hm : ModEq d u v) : Dvd d (v - u) := by
  have hr := mod_eq_val hm
  have h1 := Nat.div_add_mod u d
  have h2 := Nat.div_add_mod v d
  have hq : u / d ≤ v / d := Nat.div_le_div_right huv
  have hmul : d * (v / d - u / d) = d * (v / d) - d * (u / d) := Nat.mul_sub_left_distrib d (v / d) (u / d)
  have heq : v - u = d * (v / d - u / d) := by omega
  apply dvd_of_mod_zero
  rw [heq, Nat.mul_mod_right]

theorem crt_ordered_quotient {m n u v : Nat}
    (huv : u ≤ v) (hc : Coprime m n) (hm : ModEq m u v) (hn : ModEq n u v) :
    ModEq (m * n) u v := by
  have dm := diff_dvd_from_rem huv hm
  have dn := diff_dvd_from_rem huv hn
  have hmq : m * ((v - u) / m) = v - u := by
    have h0 := dvd_mod_zero dm
    have hd := Nat.div_add_mod (v - u) m
    omega
  have dnq : Dvd n ((v - u) / m) := by
    apply coprime_dvd_of_dvd_mul_left (coprime_comm hc)
    rw [hmq]
    exact dn
  have hnq : n * (((v - u) / m) / n) = (v - u) / m := by
    have h0 := dvd_mod_zero dnq
    have hd := Nat.div_add_mod ((v - u) / m) n
    omega
  have hv_eq : v = u + (m * n) * (((v - u) / m) / n) := by
    have hp : (m * n) * (((v - u) / m) / n) = v - u := by rw [Nat.mul_assoc, hnq, hmq]
    omega
  have hmod : u % (m * n) = v % (m * n) := by rw [hv_eq, Nat.add_mul_mod_self_left]
  exact mod_eq_trans (mod_eq_refl (m * n) u) (by
    have h := mod_eq_refl (m * n) v
    have hv0 := mod_eq_val h
    rw [← hmod] at hv0
    exact (by
      have h' : u % (m * n) = v % (m * n) := hmod
      exact Tengai.Arithmetic.mod_eq_of_eq h'))

theorem crt_coprime_unique {m n x y : Nat}
    (hc : Coprime m n) (hm : ModEq m x y) (hn : ModEq n x y) : ModEq (m * n) x y := by
  if hxy : x ≤ y then
    exact crt_ordered_quotient hxy hc hm hn
  else
    have hm' : ModEq m y x := by
      have e := mod_eq_val hm; exact mod_eq_of_eq e.symm
    have hn' : ModEq n y x := by
      have e := mod_eq_val hn; exact mod_eq_of_eq e.symm
    have hr := crt_ordered_quotient (by omega) hc hm' hn'
    exact mod_eq_of_eq (mod_eq_val hr).symm

end Tawatur.CrtEuclidQuotient
