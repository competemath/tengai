import Tengai.Arithmetic.Divisibility

/-!
# Tengai.Arithmetic.Primes

Canonical primality noun (`IsPrime`), least prime divisor existence, Euclid's prime lemma,
and the Gold Pillar theorem `exists_prime_gt` (Infinitude of Primes, 3/3 independent proofs in `Tengai` + `tawatur/`).
Distilled from `Tengoku v2.0.0` (`mathlib-data:exists_infinite_primes`, `formalbook:infinity_of_primes₁`,
`formalbook:infinity_of_primes₂`, `mathlib-data:Prime.dvd_mul`).
-/

namespace Tengai.Arithmetic

/-- Sealed primality predicate: `1 < p` and its only divisors are `1` and `p`. -/
structure IsPrime (p : Nat) : Prop where
  private mk ::
  one_lt : 1 < p
  dvd_only : ∀ d : Nat, Dvd d p → d = 1 ∨ d = p

theorem is_prime_intro {p : Nat} (h1 : 1 < p) (h2 : ∀ d : Nat, Dvd d p → d = 1 ∨ d = p) :
    IsPrime p :=
  ⟨h1, h2⟩

theorem is_prime_one_lt {p : Nat} (hp : IsPrime p) : 1 < p :=
  hp.one_lt

theorem is_prime_pos {p : Nat} (hp : IsPrime p) : 0 < p := by
  have h := is_prime_one_lt hp
  omega

theorem is_prime_dvd_cases {p d : Nat} (hp : IsPrime p) (hd : Dvd d p) : d = 1 ∨ d = p :=
  hp.dvd_only d hd

theorem not_is_prime_zero : ¬ IsPrime 0 := by
  intro hp
  have h := is_prime_one_lt hp
  omega

theorem not_is_prime_one : ¬ IsPrime 1 := by
  intro hp
  have h := is_prime_one_lt hp
  omega

theorem is_prime_two : IsPrime 2 := by
  refine is_prime_intro (by omega) ?_
  intro d hd
  have hle := dvd_le_of_pos (by omega) hd
  if hd0 : d = 0 then
    have e := dvd_mod_zero hd
    rw [hd0] at e
    omega
  else
    omega

theorem is_prime_three : IsPrime 3 := by
  refine is_prime_intro (by omega) ?_
  intro d hd
  have hle := dvd_le_of_pos (by omega) hd
  have e := dvd_mod_zero hd
  if hd0 : d = 0 then
    rw [hd0] at e
    omega
  else if hd2 : d = 2 then
    rw [hd2] at e
    omega
  else
    omega

theorem not_is_prime_four : ¬ IsPrime 4 := by
  intro hp
  have h24 : Dvd 2 4 := dvd_of_mod_zero rfl
  have hc := is_prime_dvd_cases hp h24
  omega

theorem prime_coprime_of_not_dvd {p a : Nat} (hp : IsPrime p) (hnd : ¬ Dvd p a) : Coprime p a := by
  apply coprime_of_gcd_one
  have dg : Dvd (Nat.gcd p a) p := dvd_of_mod_zero (Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left p a))
  have da : Dvd (Nat.gcd p a) a := dvd_of_mod_zero (Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right p a))
  cases is_prime_dvd_cases hp dg with
  | inl h1 => exact h1
  | inr hgp =>
    rw [hgp] at da
    exact False.elim (hnd da)

/-- Euclid's prime lemma (distilled from `Tengoku v2.0.0` `mathlib-data:Prime.dvd_mul`). -/
theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (hd : Dvd p (a * b)) : Dvd p a ∨ Dvd p b := by
  if ha : Dvd p a then
    exact Or.inl ha
  else
    have hc := prime_coprime_of_not_dvd hp ha
    exact Or.inr (coprime_dvd_of_dvd_mul_left hc hd)

/-- Every natural number `n ≥ 2` has a prime divisor (via strong induction). -/
theorem exists_prime_dvd {n : Nat} (hn : 1 < n) : ∃ p : Nat, IsPrime p ∧ Dvd p n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    if hp : ∀ d : Nat, Dvd d n → d = 1 ∨ d = n then
      exact ⟨n, is_prime_intro hn hp, dvd_refl n⟩
    else
      have hex : ∃ d : Nat, Dvd d n ∧ d ≠ 1 ∧ d ≠ n := by
        apply Classical.byContradiction
        intro hno
        apply hp
        intro d hd
        apply Classical.byContradiction
        intro hne
        apply hno
        exact ⟨d, hd, fun h1 => hne (Or.inl h1), fun hn' => hne (Or.inr hn')⟩
      obtain ⟨d, hdn, hd1, hdn'⟩ := hex
      have hle := dvd_le_of_pos (by omega) hdn
      have hdpos : 0 < d := by
        if hz : d = 0 then
          have e := dvd_mod_zero hdn
          rw [hz] at e
          omega
        else
          omega
      have h1d : 1 < d := by omega
      have hlt : d < n := by omega
      obtain ⟨p, hpp, hpd⟩ := ih d hlt h1d
      exact ⟨p, hpp, dvd_trans hpd hdn⟩

/-- Factorial function on `Nat`, sealed as `@[irreducible]` after its API lemmas. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_zero : fact 0 = 1 :=
  rfl

theorem fact_succ (n : Nat) : fact (n + 1) = (n + 1) * fact n :=
  rfl

attribute [irreducible] fact

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero =>
    rw [fact_zero]
    omega
  | succ k ih =>
    rw [fact_succ]
    have hmul : 1 * 1 ≤ (k + 1) * fact k := Nat.mul_le_mul (by omega) ih
    omega

theorem dvd_fact_of_pos_le {k n : Nat} (hk : 0 < k) (hkn : k ≤ n) : Dvd k (fact n) := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [fact_succ]
    if heq : k = m + 1 then
      rw [heq]
      exact dvd_mul_right (dvd_refl (m + 1))
    else
      exact dvd_mul_left (ih (by omega))

/-- Infinitude of Primes (Primary proof: Euclid's factorial construction `n! + 1`).
    Gold Pillar (`3/3` independent proofs with Fermat numbers and Sylvester's sequence in `tawatur/`).
    Distilled from `Tengoku v2.0.0` (`mathlib-data:exists_infinite_primes`, `formalbook:infinity_of_primes₁`). -/
theorem exists_prime_gt (n : Nat) : ∃ p : Nat, IsPrime p ∧ n < p := by
  have hpos := fact_pos n
  obtain ⟨p, hp, hpd⟩ := exists_prime_dvd (n := fact n + 1) (by omega)
  refine ⟨p, hp, ?_⟩
  apply Classical.byContradiction
  intro hnot
  have hle : p ≤ n := by omega
  have hp_pos := is_prime_pos hp
  have hpf : Dvd p (fact n) := dvd_fact_of_pos_le hp_pos hle
  have hp1 : Dvd p 1 := dvd_add_right_of_dvd hpd hpf
  exact not_dvd_one_of_one_lt (is_prime_one_lt hp) hp1

end Tengai.Arithmetic
