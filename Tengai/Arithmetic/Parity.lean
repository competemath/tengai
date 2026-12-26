/-!
# Tengai.Arithmetic.Parity

Canonical parity nouns (`Even`, `Odd`) and modular square laws on `Nat`.
Distilled from `Tengoku v2.0.0` (`mathlib-data` / `mathlib-numbertheory`).
-/

namespace Tengai.Arithmetic

/-- Sealed parity predicate: `n` is divisible by 2. -/
structure Even (n : Nat) : Prop where
  private mk ::
  spec : n % 2 = 0

/-- Sealed odd parity predicate: `n` leaves remainder 1 modulo 2. -/
structure Odd (n : Nat) : Prop where
  private mk ::
  spec : n % 2 = 1

theorem even_of_mod_two {n : Nat} (h : n % 2 = 0) : Even n :=
  ⟨h⟩

theorem even_mod_two {n : Nat} (h : Even n) : n % 2 = 0 :=
  h.spec

theorem odd_of_mod_two {n : Nat} (h : n % 2 = 1) : Odd n :=
  ⟨h⟩

theorem odd_mod_two {n : Nat} (h : Odd n) : n % 2 = 1 :=
  h.spec

theorem even_zero : Even 0 :=
  even_of_mod_two rfl

theorem odd_one : Odd 1 :=
  odd_of_mod_two rfl

theorem even_two : Even 2 :=
  even_of_mod_two rfl

theorem even_two_mul (k : Nat) : Even (2 * k) :=
  even_of_mod_two (by omega)

theorem odd_two_mul_add_one (k : Nat) : Odd (2 * k + 1) :=
  odd_of_mod_two (by omega)

theorem even_exists_double {n : Nat} (h : Even n) : ∃ k : Nat, n = 2 * k :=
  ⟨n / 2, by have e := even_mod_two h; omega⟩

theorem odd_exists_double_add_one {n : Nat} (h : Odd n) : ∃ k : Nat, n = 2 * k + 1 :=
  ⟨n / 2, by have e := odd_mod_two h; omega⟩

theorem even_not_odd {n : Nat} (he : Even n) (ho : Odd n) : False := by
  have h1 := even_mod_two he
  have h2 := odd_mod_two ho
  omega

theorem even_or_odd (n : Nat) : Even n ∨ Odd n := by
  if h : n % 2 = 0 then
    exact Or.inl (even_of_mod_two h)
  else
    exact Or.inr (odd_of_mod_two (by omega))

theorem even_add_even {a b : Nat} (ha : Even a) (hb : Even b) : Even (a + b) := by
  have h1 := even_mod_two ha
  have h2 := even_mod_two hb
  exact even_of_mod_two (by omega)

theorem odd_add_odd {a b : Nat} (ha : Odd a) (hb : Odd b) : Even (a + b) := by
  have h1 := odd_mod_two ha
  have h2 := odd_mod_two hb
  exact even_of_mod_two (by omega)

theorem even_add_odd {a b : Nat} (ha : Even a) (hb : Odd b) : Odd (a + b) := by
  have h1 := even_mod_two ha
  have h2 := odd_mod_two hb
  exact odd_of_mod_two (by omega)

theorem even_mul_left {a : Nat} (b : Nat) (ha : Even a) : Even (a * b) := by
  have h1 := even_mod_two ha
  apply even_of_mod_two
  rw [Nat.mul_mod, h1]
  omega

theorem even_mul_right (a : Nat) {b : Nat} (hb : Even b) : Even (a * b) := by
  have h1 := even_mod_two hb
  apply even_of_mod_two
  rw [Nat.mul_mod, h1]
  omega

theorem odd_mul_odd {a b : Nat} (ha : Odd a) (hb : Odd b) : Odd (a * b) := by
  have h1 := odd_mod_two ha
  have h2 := odd_mod_two hb
  apply odd_of_mod_two
  rw [Nat.mul_mod, h1, h2]

theorem sq_mod_two_eq (x : Nat) : (x * x) % 2 = x % 2 := by
  have hm : (x * x) % 2 = ((x % 2) * (x % 2)) % 2 := Nat.mul_mod x x 2
  if h0 : x % 2 = 0 then
    rw [h0] at hm
    omega
  else
    have h1 : x % 2 = 1 := by omega
    rw [h1] at hm
    omega

theorem even_of_even_sq {x : Nat} (h : Even (x * x)) : Even x := by
  have e := even_mod_two h
  have s := sq_mod_two_eq x
  exact even_of_mod_two (by omega)

theorem sq_mod_three_cases (x : Nat) : ((x * x) % 3 = 0 ∧ x % 3 = 0) ∨ (x * x) % 3 = 1 := by
  have hm : (x * x) % 3 = ((x % 3) * (x % 3)) % 3 := Nat.mul_mod x x 3
  have hlt : x % 3 < 3 := Nat.mod_lt x (by omega)
  if h0 : x % 3 = 0 then
    rw [h0] at hm
    exact Or.inl ⟨by omega, h0⟩
  else if h1 : x % 3 = 1 then
    rw [h1] at hm
    exact Or.inr (by omega)
  else
    have h2 : x % 3 = 2 := by omega
    rw [h2] at hm
    exact Or.inr (by omega)

theorem sq_mod_four_cases (x : Nat) : (x * x) % 4 = 0 ∨ (x * x) % 4 = 1 := by
  have hm : (x * x) % 4 = ((x % 4) * (x % 4)) % 4 := Nat.mul_mod x x 4
  have hlt : x % 4 < 4 := Nat.mod_lt x (by omega)
  if h0 : x % 4 = 0 then
    rw [h0] at hm
    exact Or.inl (by omega)
  else if h1 : x % 4 = 1 then
    rw [h1] at hm
    exact Or.inr (by omega)
  else if h2 : x % 4 = 2 then
    rw [h2] at hm
    exact Or.inl (by omega)
  else
    have h3 : x % 4 = 3 := by omega
    rw [h3] at hm
    exact Or.inr (by omega)

theorem odd_sq_mod_eight_eq_one {x : Nat} (ho : Odd x) : (x * x) % 8 = 1 := by
  have eo := odd_mod_two ho
  have hm : (x * x) % 8 = ((x % 8) * (x % 8)) % 8 := Nat.mul_mod x x 8
  have hlt : x % 8 < 8 := Nat.mod_lt x (by omega)
  if h1 : x % 8 = 1 then
    rw [h1] at hm
    omega
  else if h3 : x % 8 = 3 then
    rw [h3] at hm
    omega
  else if h5 : x % 8 = 5 then
    rw [h5] at hm
    omega
  else
    have h7 : x % 8 = 7 := by omega
    rw [h7] at hm
    omega

end Tengai.Arithmetic
