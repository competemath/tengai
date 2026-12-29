import Tengai.Arithmetic.Divisibility

namespace Tawatur.CrtModValGcd

open Tengai.Arithmetic

theorem ordered_mod_diff_nat_dvd {d u v : Nat} (huv : u ≤ v) (heq : u % d = v % d) :
    d ∣ (v - u) := by
  have hd1 := Nat.div_add_mod u d
  have hd2 := Nat.div_add_mod v d
  have hsub : v - u = d * (v / d - u / d) := by
    have hle_div : u / d ≤ v / d := Nat.div_le_div_right huv
    have hmul : d * (v / d - u / d) = d * (v / d) - d * (u / d) := Nat.mul_sub_left_distrib d (v / d) (u / d)
    omega
  exact ⟨v / d - u / d, hsub⟩

theorem ordered_crt_eq {m n u v : Nat}
    (huv : u ≤ v) (hc : Coprime m n) (em : u % m = v % m) (en : u % n = v % n) :
    u % (m * n) = v % (m * n) := by
  have dm := ordered_mod_diff_nat_dvd huv em
  have dn := ordered_mod_diff_nat_dvd huv en
  obtain ⟨k, hk⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd (coprime_gcd_one hc) dm dn
  have hv : v = u + (m * n) * k := by omega
  rw [hv, Nat.add_mul_mod_self_left]

theorem crt_coprime_unique {m n x y : Nat}
    (hc : Coprime m n) (hm : ModEq m x y) (hn : ModEq n x y) : ModEq (m * n) x y := by
  have em := mod_eq_val hm
  have en := mod_eq_val hn
  apply mod_eq_of_eq
  if hxy : x ≤ y then
    exact ordered_crt_eq hxy hc em en
  else
    exact (ordered_crt_eq (by omega) hc em.symm en.symm).symm

end Tawatur.CrtModValGcd
