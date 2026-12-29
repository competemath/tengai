import Tengai.Arithmetic.Modular

namespace Tawatur.FermatFivePowResidue

open Tengai.Arithmetic

theorem pow_nat_five_expand (x : Nat) : powNat x 5 = x * x * x * x * x := by
  rw [pow_nat_succ, pow_nat_succ, pow_nat_succ, pow_nat_succ, pow_nat_succ, pow_nat_zero]
  grind

theorem residue_mod_five_self (a : Nat) : ModEq 5 a (a % 5) :=
  mod_eq_of_eq (Nat.mod_mod a 5).symm

theorem small_residue_fifth_mod_five (r : Nat) (hr : r < 5) : ModEq 5 (powNat r 5) r := by
  rw [pow_nat_five_expand]
  if h0 : r = 0 then subst h0; exact mod_eq_of_eq rfl
  else if h1 : r = 1 then subst h1; exact mod_eq_of_eq rfl
  else if h2 : r = 2 then subst h2; exact mod_eq_of_eq (by decide)
  else if h3 : r = 3 then subst h3; exact mod_eq_of_eq (by decide)
  else
    have h4 : r = 4 := by omega
    subst h4
    exact mod_eq_of_eq (by decide)

theorem fermat_fifth_mod_five (a : Nat) : ModEq 5 (a * a * a * a * a) a := by
  rw [← pow_nat_five_expand a]
  have h1 := mod_eq_pow 5 a (a % 5) (residue_mod_five_self a) 5
  have h2 := small_residue_fifth_mod_five (a % 5) (Nat.mod_lt a (by omega))
  have h3 := mod_eq_symm (residue_mod_five_self a)
  exact mod_eq_trans (mod_eq_trans h1 h2) h3

end Tawatur.FermatFivePowResidue
