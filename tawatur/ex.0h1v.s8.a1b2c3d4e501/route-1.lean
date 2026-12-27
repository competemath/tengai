import Tengai.Arithmetic.Primes
import Tengai.Combinatorics.Counting

/-!
# Alternate Route 1 for `Tengai.Arithmetic.exists_prime_gt`: Fermat Numbers (Goldbach / FormalBook)

Distilled from `Tengoku v2.0.0` (`formalbook:fermatProduct`, `formalbook:infinity_of_primes₂`).
Uses Fermat numbers `F k = 2^(2^k) + 1`, Goldbach's product identity `∏_{i<k} F i + 2 = F k`,
pairwise coprimality of distinct Fermat numbers, and `pigeonhole_nat` (zero factorials).
-/

namespace Tawatur.PrimesFermat

open Tengai.Arithmetic
open Tengai.Combinatorics

def fermatPow : Nat → Nat
  | 0 => 2
  | k + 1 => fermatPow k * fermatPow k

def fermatNum (k : Nat) : Nat :=
  fermatPow k + 1

def fermatProd : Nat → Nat
  | 0 => 1
  | k + 1 => fermatProd k * fermatNum k

theorem fermat_pow_ge_two (k : Nat) : 2 ≤ fermatPow k := by
  induction k with
  | zero => exact Nat.le_refl 2
  | succ m ih =>
    change 2 ≤ fermatPow m * fermatPow m
    have h4 : 2 * 2 ≤ fermatPow m * fermatPow m := Nat.mul_le_mul ih ih
    omega

theorem fermat_num_odd (k : Nat) : Odd (fermatNum k) := by
  have hev : Even (fermatPow k) := by
    induction k with
    | zero => exact even_two
    | succ m ih =>
      change Even (fermatPow m * fermatPow m)
      exact even_mul_left (fermatPow m) ih
  have e := even_mod_two hev
  exact odd_of_mod_two (by change (fermatPow k + 1) % 2 = 1; omega)

/-- Goldbach's identity: `∏_{i < k} F_i + 2 = F_k`. -/
theorem fermat_prod_add_two (k : Nat) : fermatProd k + 2 = fermatNum k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    change fermatProd m * (fermatPow m + 1) + 2 = fermatPow m * fermatPow m + 1
    have hp : fermatProd m + 2 = fermatPow m + 1 := ih
    have h2 := fermat_pow_ge_two m
    have hex : fermatProd m = fermatPow m - 1 := by omega
    have hmul : (fermatPow m - 1) * (fermatPow m + 1) + 1 = fermatPow m * fermatPow m := by
      let u := fermatPow m - 1
      have hfu : fermatPow m = u + 1 := by omega
      rw [hfu]
      grind
    rw [hex]
    omega

theorem fermat_dvd_prod {j k : Nat} (hjk : j < k) : Dvd (fermatNum j) (fermatProd k) := by
  induction k with
  | zero => omega
  | succ m ih =>
    change Dvd (fermatNum j) (fermatProd m * fermatNum m)
    if heq : j = m then
      rw [heq]
      exact dvd_mul_left (dvd_refl (fermatNum m))
    else
      exact dvd_mul_right (ih (by omega))

theorem fermat_coprime {j k : Nat} (hjk : j < k) : Coprime (fermatNum j) (fermatNum k) := by
  apply coprime_of_common_dvd_one
  intro d hdj hdk
  have hdp : Dvd d (fermatProd k) := dvd_trans hdj (fermat_dvd_prod hjk)
  have hsum : Dvd d (fermatProd k + 2) := by
    rw [fermat_prod_add_two k]
    exact hdk
  have hd2 : Dvd d 2 := dvd_add_right_of_dvd hsum hdp
  have hle := dvd_le_of_pos (by omega) hd2
  if hd0 : d = 0 then
    have e := dvd_mod_zero hd2
    rw [hd0] at e
    omega
  else if hd2eq : d = 2 then
    rw [hd2eq] at hdj
    exact False.elim (even_not_odd (dvd_two_to_even hdj) (fermat_num_odd j))
  else
    have hd1 : d = 1 := by omega
    rw [hd1]
    exact dvd_refl 1

theorem exists_prime_gt (n : Nat) : ∃ p : Nat, IsPrime p ∧ n < p := by
  have hpick : ∀ k : Nat, ∃ p : Nat, IsPrime p ∧ Dvd p (fermatNum k) := fun k =>
    exists_prime_dvd (by have h := fermat_pow_ge_two k; change 1 < fermatPow k + 1; omega)
  let seq : Nat → Nat := fun k => Classical.choose (hpick k)
  have hseq_p : ∀ k : Nat, IsPrime (seq k) := fun k => (Classical.choose_spec (hpick k)).1
  have hseq_d : ∀ k : Nat, Dvd (seq k) (fermatNum k) := fun k => (Classical.choose_spec (hpick k)).2
  apply Classical.byContradiction
  intro hno
  have hbound : ∀ i : Nat, i < (n + 1) + 1 → seq i < n + 1 := by
    intro i _
    apply Classical.byContradiction
    intro hnot
    exact hno ⟨seq i, hseq_p i, by omega⟩
  obtain ⟨i, j, hij, _, heq⟩ := pigeonhole_nat (n + 1) seq hbound
  have hcop := fermat_coprime hij
  have hdi : Dvd (seq i) (fermatNum i) := hseq_d i
  have hdj : Dvd (seq i) (fermatNum j) := by
    rw [heq]
    exact hseq_d j
  have hd1 : Dvd (seq i) 1 := by
    have hg := coprime_gcd_one hcop
    have di := dvd_exists_mul hdi
    have dj := dvd_exists_mul hdj
    have dg : seq i ∣ Nat.gcd (fermatNum i) (fermatNum j) := Nat.dvd_gcd di dj
    rw [hg] at dg
    exact dvd_of_mod_zero (Nat.mod_eq_zero_of_dvd dg)
  exact not_dvd_one_of_one_lt (is_prime_one_lt (hseq_p i)) hd1

end Tawatur.PrimesFermat
