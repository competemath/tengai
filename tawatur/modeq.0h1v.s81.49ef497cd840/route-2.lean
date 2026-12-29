import Tengai.Arithmetic.Modular

namespace Tawatur.FermatFivePolyDiff

open Tengai.Arithmetic

theorem fifth_ge_self (a : Nat) : a ≤ a * a * a * a * a := by
  match a with
  | 0 => omega
  | k + 1 =>
    have hkp : 1 ≤ k + 1 := by omega
    have p2 : 1 * 1 ≤ (k + 1) * (k + 1) := Nat.mul_le_mul hkp hkp
    have p4 : 1 * 1 ≤ ((k + 1) * (k + 1)) * ((k + 1) * (k + 1)) := Nat.mul_le_mul p2 p2
    have h1 : 1 ≤ (k + 1) * (k + 1) * (k + 1) * (k + 1) := by grind
    have hm : (k + 1) * 1 ≤ (k + 1) * ((k + 1) * (k + 1) * (k + 1) * (k + 1)) :=
      Nat.mul_le_mul_left (k + 1) h1
    grind

theorem fourth_sub_one_dvd_five_of_sq_cases (a : Nat) :
    a % 5 = 0 ∨ Dvd 5 (a * a * a * a - 1) := by
  if ha_zero : a = 0 then
    subst ha_zero
    exact Or.inl rfl
  else
    have ha_pos : 1 ≤ a := by omega
    have p2 : 1 * 1 ≤ a * a := Nat.mul_le_mul ha_pos ha_pos
    have p4 : 1 * 1 ≤ (a * a) * (a * a) := Nat.mul_le_mul p2 p2
    have h4_ge : 1 ≤ a * a * a * a := by grind
    rcases sq_mod_five_cases a with h0 | h1 | h4
    · have ha0 : a % 5 = 0 := by
        let r := a % 5
        have hr : r < 5 := Nat.mod_lt a (by omega)
        have hrm : (a * a) % 5 = (r * r) % 5 := Nat.mul_mod a a 5
        if hr0 : r = 0 then exact hr0
        else if hr1 : r = 1 then rw [hr1] at hrm; omega
        else if hr2 : r = 2 then rw [hr2] at hrm; omega
        else if hr3 : r = 3 then rw [hr3] at hrm; omega
        else
          have hr4 : r = 4 := by omega
          rw [hr4] at hrm; omega
      exact Or.inl ha0
    · right
      have hq : (a * a) = 5 * ((a * a) / 5) + 1 := by
        have hd := Nat.div_add_mod (a * a) 5; omega
      let q := (a * a) / 5
      have h4eq : a * a * a * a - 1 = 5 * (5 * q * q + 2 * q) := by
        have ha4 : a * a * a * a = 5 * (5 * q * q + 2 * q) + 1 := by
          have hm : a * a * a * a = (a * a) * (a * a) := by grind
          rw [hm, hq]; grind
        omega
      exact dvd_of_exists_mul ⟨5 * q * q + 2 * q, h4eq⟩
    · right
      have hq : (a * a) = 5 * ((a * a) / 5) + 4 := by
        have hd := Nat.div_add_mod (a * a) 5; omega
      let q := (a * a) / 5
      have h4eq : a * a * a * a - 1 = 5 * (5 * q * q + 8 * q + 3) := by
        have ha4 : a * a * a * a = 5 * (5 * q * q + 8 * q + 3) + 1 := by
          have hm : a * a * a * a = (a * a) * (a * a) := by grind
          rw [hm, hq]; grind
        omega
      exact dvd_of_exists_mul ⟨5 * q * q + 8 * q + 3, h4eq⟩

theorem dvd_five_fifth_sub_self (a : Nat) : Dvd 5 (a * a * a * a * a - a) := by
  rcases fourth_sub_one_dvd_five_of_sq_cases a with ha0 | hd4
  · have ha : a = 5 * (a / 5) := by have hd := Nat.div_add_mod a 5; omega
    let q := a / 5
    have hex : a * a * a * a * a - a = 5 * (q * (a * a * a * a) - q) := by
      have hge : 1 ≤ a * a * a * a ∨ q = 0 := by
        if hq0 : q = 0 then exact Or.inr hq0
        else
          have hap : 1 ≤ a := by omega
          have p2 := Nat.mul_le_mul hap hap
          have p4 := Nat.mul_le_mul p2 p2
          exact Or.inl (by grind)
      rcases hge with h1 | hq0
      · have hm1 : a * a * a * a * a = 5 * (q * (a * a * a * a)) := by
          conv => lhs; arg 1; arg 1; arg 1; arg 1; rw [ha]
          grind
        have hle : q ≤ q * (a * a * a * a) := by
          have hm := Nat.mul_le_mul_left q h1; omega
        have hsub : 5 * (q * (a * a * a * a) - q) = 5 * (q * (a * a * a * a)) - 5 * q :=
          Nat.mul_sub_left_distrib 5 (q * (a * a * a * a)) q
        omega
      · have ha_z : a = 0 := by omega
        rw [ha_z]
        omega
    exact dvd_of_exists_mul ⟨(a / 5) * (a * a * a * a) - (a / 5), hex⟩
  · if ha0 : a = 0 then
      subst ha0; exact dvd_zero 5
    else
      obtain ⟨k, hk⟩ := dvd_exists_mul hd4
      have hge1 : 1 ≤ a * a * a * a := by
        have p1 : 1 ≤ a := by omega
        have p2 := Nat.mul_le_mul p1 p1
        have p4 := Nat.mul_le_mul p2 p2
        grind
      have ha4 : a * a * a * a = 5 * k + 1 := by omega
      have h5 : a * a * a * a * a - a = 5 * (k * a) := by
        have hm : a * a * a * a * a = (a * a * a * a) * a := by grind
        rw [hm, ha4]
        have hexp : (5 * k + 1) * a = 5 * (k * a) + a := by grind
        omega
      exact dvd_of_exists_mul ⟨k * a, h5⟩

theorem fermat_fifth_mod_five (a : Nat) : ModEq 5 (a * a * a * a * a) a :=
  mod_eq_of_dvd_diff (fifth_ge_self a) (dvd_five_fifth_sub_self a)

end Tawatur.FermatFivePolyDiff
