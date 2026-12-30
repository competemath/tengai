import Tengai.Arithmetic.Divisibility

namespace Tawatur.SixConsecModEq

open Tengai.Arithmetic

theorem mod_six_residue_congr (k : Nat) : ModEq 6 k (k % 6) :=
  mod_eq_of_eq (Nat.mod_mod k 6).symm

theorem residue_triple_zero_mod_six (r : Nat) (hr : r < 6) :
    ModEq 6 (r * (r + 1) * (r + 2)) 0 := by
  if h0 : r = 0 then subst h0; exact mod_eq_of_eq (by decide)
  else if h1 : r = 1 then subst h1; exact mod_eq_of_eq (by decide)
  else if h2 : r = 2 then subst h2; exact mod_eq_of_eq (by decide)
  else if h3 : r = 3 then subst h3; exact mod_eq_of_eq (by decide)
  else if h4 : r = 4 then subst h4; exact mod_eq_of_eq (by decide)
  else
    have h5 : r = 5 := by omega
    subst h5
    exact mod_eq_of_eq (by decide)

theorem shift_mod_six_congr (n c : Nat) : ModEq 6 (n + c) ((n % 6) + c) :=
  mod_eq_add (mod_six_residue_congr n) (mod_eq_refl 6 c)

theorem dvd_six_consec_prod (n : Nat) : Dvd 6 (n * (n + 1) * (n + 2)) := by
  have c0 := mod_six_residue_congr n
  have c1 := shift_mod_six_congr n 1
  have c2 := shift_mod_six_congr n 2
  have cm := mod_eq_mul (mod_eq_mul c0 c1) c2
  have cz := residue_triple_zero_mod_six (n % 6) (Nat.mod_lt n (by omega))
  exact mod_eq_zero_to_dvd (mod_eq_trans cm cz)

end Tawatur.SixConsecModEq
