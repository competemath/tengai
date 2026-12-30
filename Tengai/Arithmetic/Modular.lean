import Tengai.Arithmetic.Primes

/-!
# Tengai.Arithmetic.Modular

Modular powers (`powNat`), Fermat's Little Theorem mod small primes (`2, 3, 5`), Chinese Remainder
Uniqueness (`crt_coprime_unique`), Legendre's Three-Square mod-8 obstruction, consecutive product
divisibility (`2 | n(n+1)`, `3 | n(n+1)(n+2)`, `6 | n(n+1)(n+2)`), and geometric difference-of-powers
divisibility (`(b - 1) | (b^n - 1)`).
-/

namespace Tengai.Arithmetic

/-- Canonical natural-number exponentiation, sealed as `@[irreducible]` after its API lemmas. -/
def powNat (b : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => b * powNat b n

theorem pow_nat_zero (b : Nat) : powNat b 0 = 1 := rfl
theorem pow_nat_succ (b n : Nat) : powNat b (n + 1) = b * powNat b n := rfl

attribute [irreducible] powNat

theorem pow_nat_one (b : Nat) : powNat b 1 = b := by
  rw [pow_nat_succ, pow_nat_zero]
  omega

theorem one_pow_nat (n : Nat) : powNat 1 n = 1 := by
  induction n with
  | zero => exact pow_nat_zero 1
  | succ k ih =>
    rw [pow_nat_succ, ih, Nat.one_mul]

theorem pow_nat_pos {b : Nat} (hb : 0 < b) (n : Nat) : 0 < powNat b n := by
  induction n with
  | zero =>
    rw [pow_nat_zero]
    omega
  | succ k ih =>
    rw [pow_nat_succ]
    have hm : 1 * 1 ≤ b * powNat b k := Nat.mul_le_mul hb ih
    omega

theorem pow_nat_ge_one {b : Nat} (hb : 1 ≤ b) (n : Nat) : 1 ≤ powNat b n :=
  pow_nat_pos (by omega) n

theorem pow_nat_add (b m n : Nat) : powNat b (m + n) = powNat b m * powNat b n := by
  induction m with
  | zero =>
    have hz : 0 + n = n := Nat.zero_add n
    rw [hz, pow_nat_zero]
    omega
  | succ k ih =>
    have hs : k + 1 + n = (k + n) + 1 := by omega
    rw [hs, pow_nat_succ, pow_nat_succ, ih]
    grind

theorem mod_eq_pow (m a b : Nat) (h : ModEq m a b) (n : Nat) :
    ModEq m (powNat a n) (powNat b n) := by
  induction n with
  | zero =>
    rw [pow_nat_zero, pow_nat_zero]
    exact mod_eq_refl m 1
  | succ k ih =>
    rw [pow_nat_succ, pow_nat_succ]
    exact mod_eq_mul h ih

/-- Geometric difference-of-powers divisibility: `(b - 1)` divides `b^n - 1` for all `1 ≤ b`. -/
theorem pow_sub_one_dvd {b : Nat} (hb : 1 ≤ b) (n : Nat) : Dvd (b - 1) (powNat b n - 1) := by
  induction n with
  | zero =>
    rw [pow_nat_zero]
    exact dvd_zero (b - 1)
  | succ k ih =>
    rw [pow_nat_succ]
    have hge : 1 ≤ powNat b k := pow_nat_ge_one hb k
    obtain ⟨q, hq⟩ := dvd_exists_mul ih
    refine dvd_of_exists_mul ⟨powNat b k + q, ?_⟩
    have hsplit : b * powNat b k - 1 = (b - 1) * powNat b k + (powNat b k - 1) := by
      let d := b - 1
      have hb' : b = d + 1 := by omega
      let p := powNat b k - 1
      have hp : powNat b k = p + 1 := by omega
      have hmul : (d + 1) * (p + 1) = d * (p + 1) + (p + 1) := by grind
      have hd_sub : b - 1 = d := rfl
      have hp_sub : powNat b k - 1 = p := rfl
      rw [hd_sub, hp_sub, hp, hb', hmul]
      omega
    rw [hsplit, hq, Nat.mul_add]

theorem mod_eq_of_dvd_diff {m a b : Nat} (hle : b ≤ a) (hd : Dvd m (a - b)) : ModEq m a b := by
  obtain ⟨k, hk⟩ := dvd_exists_mul hd
  have ha : a = b + m * k := by omega
  apply mod_eq_of_eq
  rw [ha, Nat.add_mul_mod_self_left]

theorem dvd_diff_of_mod_eq {m a b : Nat} (hle : b ≤ a) (hm : ModEq m a b) : Dvd m (a - b) := by
  have ev := mod_eq_val hm
  if hm0 : m = 0 then
    subst hm0
    have heq : a = b := by
      rw [Nat.mod_zero, Nat.mod_zero] at ev
      exact ev
    have hz : a - b = 0 := by omega
    rw [hz]
    exact dvd_zero 0
  else
    have hdiv_a := Nat.div_add_mod a m
    have hdiv_b := Nat.div_add_mod b m
    rw [← ev] at hdiv_b
    have hq_le : b / m ≤ a / m := by
      apply Classical.byContradiction
      intro hnot
      have hgt : a / m + 1 ≤ b / m := by omega
      have hmul : m * (a / m) + m ≤ m * (b / m) := by
        have hm1 : m * (a / m + 1) ≤ m * (b / m) := Nat.mul_le_mul_left m hgt
        rw [Nat.mul_add, Nat.mul_one] at hm1
        exact hm1
      have hlt : a % m < m := Nat.mod_lt a (by omega)
      omega
    refine dvd_of_exists_mul ⟨a / m - b / m, ?_⟩
    have hsub : m * (a / m - b / m) + m * (b / m) = m * (a / m) := by
      rw [← Nat.mul_add]
      have hqq : a / m - b / m + b / m = a / m := by omega
      rw [hqq]
    omega

/-- Chinese Remainder Uniqueness: coprime moduli `m, n` determine congruence modulo `m * n`.
    Gold Pillar (`3/3` independent proofs with quotient-lifting and symmetric residue cancellation in `tawatur/`). -/
theorem crt_coprime_unique {m n x y : Nat}
    (hc : Coprime m n) (hm : ModEq m x y) (hn : ModEq n x y) : ModEq (m * n) x y := by
  if hxy : y ≤ x then
    have dm : Dvd m (x - y) := dvd_diff_of_mod_eq hxy hm
    have dn : Dvd n (x - y) := dvd_diff_of_mod_eq hxy hn
    have dmn : Dvd (m * n) (x - y) := coprime_mul_dvd hc dm dn
    exact mod_eq_of_dvd_diff hxy dmn
  else
    have hyx : x ≤ y := by omega
    have dm : Dvd m (y - x) := dvd_diff_of_mod_eq hyx (mod_eq_symm hm)
    have dn : Dvd n (y - x) := dvd_diff_of_mod_eq hyx (mod_eq_symm hn)
    have dmn : Dvd (m * n) (y - x) := coprime_mul_dvd hc dm dn
    exact mod_eq_symm (mod_eq_of_dvd_diff hyx dmn)

theorem fermat_little_three {a : Nat} (hnd : ¬ Dvd 3 a) : ModEq 3 (a * a) 1 := by
  cases sq_mod_three_cases a with
  | inl h0 =>
    exact False.elim (hnd (dvd_of_mod_zero h0.2))
  | inr h1 =>
    exact mod_eq_of_eq h1

/-- Fermat's Little Theorem modulo 3 in universal form: `a^3 ≡ a (mod 3)` for every `a : Nat`. -/
theorem fermat_cube_mod_three (a : Nat) : ModEq 3 (a * a * a) a := by
  have hm : (a * a * a) % 3 = ((a % 3) * (a % 3) * (a % 3)) % 3 := by
    have h1 : (a * a * a) % 3 = (((a * a) % 3) * (a % 3)) % 3 := Nat.mul_mod (a * a) a 3
    have h2 : (a * a) % 3 = ((a % 3) * (a % 3)) % 3 := Nat.mul_mod a a 3
    rw [h1, h2, Nat.mod_mul_mod]
  have hlt : a % 3 < 3 := Nat.mod_lt a (by omega)
  apply mod_eq_of_eq
  if h0 : a % 3 = 0 then
    rw [h0] at hm ⊢
    exact hm
  else if h1 : a % 3 = 1 then
    rw [h1] at hm ⊢
    exact hm
  else
    have h2 : a % 3 = 2 := by omega
    rw [h2] at hm ⊢
    exact hm

theorem sq_mod_five_cases (x : Nat) :
    (x * x) % 5 = 0 ∨ (x * x) % 5 = 1 ∨ (x * x) % 5 = 4 := by
  have hm : (x * x) % 5 = ((x % 5) * (x % 5)) % 5 := Nat.mul_mod x x 5
  have hlt : x % 5 < 5 := Nat.mod_lt x (by omega)
  if h0 : x % 5 = 0 then
    rw [h0] at hm; exact Or.inl hm
  else if h1 : x % 5 = 1 then
    rw [h1] at hm; exact Or.inr (Or.inl hm)
  else if h2 : x % 5 = 2 then
    rw [h2] at hm; exact Or.inr (Or.inr hm)
  else if h3 : x % 5 = 3 then
    rw [h3] at hm; exact Or.inr (Or.inr hm)
  else
    have h4 : x % 5 = 4 := by omega
    rw [h4] at hm; exact Or.inr (Or.inl hm)

theorem fermat_little_five {a : Nat} (hnd : ¬ Dvd 5 a) : ModEq 5 (a * a * a * a) 1 := by
  have hsq_mod : (a * a * a * a) % 5 = (((a * a) % 5) * ((a * a) % 5)) % 5 := by
    have heq : a * a * a * a = (a * a) * (a * a) := by grind
    rw [heq, Nat.mul_mod]
  cases sq_mod_five_cases a with
  | inl h0 =>
    have hlt : a % 5 < 5 := Nat.mod_lt a (by omega)
    have hm : (a * a) % 5 = ((a % 5) * (a % 5)) % 5 := Nat.mul_mod a a 5
    have ha0 : a % 5 = 0 := by
      if z0 : a % 5 = 0 then exact z0
      else if z1 : a % 5 = 1 then rw [z1] at hm; omega
      else if z2 : a % 5 = 2 then rw [z2] at hm; omega
      else if z3 : a % 5 = 3 then rw [z3] at hm; omega
      else
        have z4 : a % 5 = 4 := by omega
        rw [z4] at hm
        omega
    exact False.elim (hnd (dvd_of_mod_zero ha0))
  | inr hrest =>
    apply mod_eq_of_eq
    cases hrest with
    | inl h1 => rw [h1] at hsq_mod; exact hsq_mod
    | inr h4 => rw [h4] at hsq_mod; exact hsq_mod

/-- Fermat's Little Theorem modulo 5 in universal form: `a^5 ≡ a (mod 5)`.
    Gold Pillar (`3/3` independent proofs). -/
theorem fermat_fifth_mod_five (a : Nat) : ModEq 5 (a * a * a * a * a) a := by
  if hd : Dvd 5 a then
    have e0 := dvd_mod_zero hd
    have hm : (a * a * a * a * a) % 5 = 0 := by
      have heq : a * a * a * a * a = a * (a * a * a * a) := by grind
      rw [heq, Nat.mul_mod, e0, Nat.zero_mul]
    apply mod_eq_of_eq
    omega
  else
    have hf4 := fermat_little_five hd
    have hm := mod_eq_mul hf4 (mod_eq_refl 5 a)
    have h1a : 1 * a = a := Nat.one_mul a
    rw [h1a] at hm
    exact hm

theorem sq_mod_eight_cases (x : Nat) :
    (x * x) % 8 = 0 ∨ (x * x) % 8 = 1 ∨ (x * x) % 8 = 4 := by
  have hm : (x * x) % 8 = ((x % 8) * (x % 8)) % 8 := Nat.mul_mod x x 8
  have hlt : x % 8 < 8 := Nat.mod_lt x (by omega)
  if h0 : x % 8 = 0 then rw [h0] at hm; exact Or.inl hm
  else if h1 : x % 8 = 1 then rw [h1] at hm; exact Or.inr (Or.inl hm)
  else if h2 : x % 8 = 2 then rw [h2] at hm; exact Or.inr (Or.inr hm)
  else if h3 : x % 8 = 3 then rw [h3] at hm; exact Or.inr (Or.inl hm)
  else if h4 : x % 8 = 4 then rw [h4] at hm; exact Or.inl hm
  else if h5 : x % 8 = 5 then rw [h5] at hm; exact Or.inr (Or.inl hm)
  else if h6 : x % 8 = 6 then rw [h6] at hm; exact Or.inr (Or.inr hm)
  else
    have h7 : x % 8 = 7 := by omega
    rw [h7] at hm
    exact Or.inr (Or.inl hm)

/-- Legendre's Three-Square Mod-8 Obstruction: no sum of three natural squares is `7 (mod 8)`.
    Gold Pillar (`3/3` independent proofs). -/
theorem not_three_sq_mod_eight_seven (a b c : Nat) : (a * a + b * b + c * c) % 8 ≠ 7 := by
  have hmod : (a * a + b * b + c * c) % 8 =
      (((a * a) % 8 + (b * b) % 8 + (c * c) % 8)) % 8 := by
    have h1 : (a * a + b * b + c * c) % 8 = (((a * a + b * b) % 8) + (c * c) % 8) % 8 :=
      Nat.add_mod (a * a + b * b) (c * c) 8
    have h2 : (a * a + b * b) % 8 = ((a * a) % 8 + (b * b) % 8) % 8 :=
      Nat.add_mod (a * a) (b * b) 8
    omega
  rcases sq_mod_eight_cases a with ha | ha | ha <;>
  rcases sq_mod_eight_cases b with hb | hb | hb <;>
  rcases sq_mod_eight_cases c with hc | hc | hc <;>
  omega

theorem even_consec_mul (n : Nat) : Even (n * (n + 1)) := by
  cases even_or_odd n with
  | inl he => exact even_mul_left (n + 1) he
  | inr ho =>
    have he1 : Even (n + 1) := by
      have eo := odd_mod_two ho
      exact even_of_mod_two (by omega)
    exact even_mul_right n he1

theorem dvd_two_consec_mul (n : Nat) : Dvd 2 (n * (n + 1)) :=
  even_to_dvd_two (even_consec_mul n)

theorem dvd_three_consec_prod (n : Nat) : Dvd 3 (n * (n + 1) * (n + 2)) := by
  have hcube : n * (n + 1) * (n + 2) = (n + 1) * (n + 1) * (n + 1) - (n + 1) := by
    grind
  have hfm := fermat_cube_mod_three (n + 1)
  have hle : n + 1 ≤ (n + 1) * (n + 1) * (n + 1) := by
    have h1 : 1 * (n + 1) ≤ ((n + 1) * (n + 1)) * (n + 1) :=
      Nat.mul_le_mul_right (n + 1) (by have hp : 1 * 1 ≤ (n + 1) * (n + 1) := Nat.mul_le_mul (by omega) (by omega); omega)
    grind
  rw [hcube]
  exact dvd_diff_of_mod_eq hle hfm

theorem coprime_two_three : Coprime 2 3 :=
  coprime_of_gcd_one rfl

/-- Product of three consecutive naturals is always divisible by 6.
    Gold Pillar (`3/3` independent proofs). -/
theorem dvd_six_consec_prod (n : Nat) : Dvd 6 (n * (n + 1) * (n + 2)) := by
  have d2 : Dvd 2 (n * (n + 1) * (n + 2)) := dvd_mul_right (dvd_two_consec_mul n)
  have d3 : Dvd 3 (n * (n + 1) * (n + 2)) := dvd_three_consec_prod n
  exact coprime_mul_dvd coprime_two_three d2 d3

theorem is_prime_five : IsPrime 5 := by
  refine is_prime_intro (by omega) ?_
  intro d hd
  have hle := dvd_le_of_pos (by omega) hd
  have e := dvd_mod_zero hd
  if hd0 : d = 0 then rw [hd0] at e; omega
  else if hd2 : d = 2 then rw [hd2] at e; omega
  else if hd3 : d = 3 then rw [hd3] at e; omega
  else if hd4 : d = 4 then rw [hd4] at e; omega
  else omega

theorem is_prime_seven : IsPrime 7 := by
  refine is_prime_intro (by omega) ?_
  intro d hd
  have hle := dvd_le_of_pos (by omega) hd
  have e := dvd_mod_zero hd
  if hd0 : d = 0 then rw [hd0] at e; omega
  else if hd2 : d = 2 then rw [hd2] at e; omega
  else if hd3 : d = 3 then rw [hd3] at e; omega
  else if hd4 : d = 4 then rw [hd4] at e; omega
  else if hd5 : d = 5 then rw [hd5] at e; omega
  else if hd6 : d = 6 then rw [hd6] at e; omega
  else omega

theorem odd_prime_of_gt_two {p : Nat} (hp : IsPrime p) (hgt : 2 < p) : Odd p := by
  cases even_or_odd p with
  | inr ho => exact ho
  | inl he =>
    have hd2 : Dvd 2 p := even_to_dvd_two he
    cases is_prime_dvd_cases hp hd2 with
    | inl h1 => omega
    | inr h2 => omega

theorem prime_sq_mod_twelve_eq_one {p : Nat} (hp : IsPrime p) (hgt : 3 < p) :
    ModEq 12 (p * p) 1 := by
  have ho : Odd p := odd_prime_of_gt_two hp (by omega)
  have h4 : ModEq 4 (p * p) 1 := by
    have h8 := odd_sq_mod_eight_eq_one ho
    apply mod_eq_of_eq
    omega
  have hnd3 : ¬ Dvd 3 p := by
    intro hd3
    cases is_prime_dvd_cases hp hd3 with
    | inl h1 => omega
    | inr h3 => omega
  have h3 : ModEq 3 (p * p) 1 := fermat_little_three hnd3
  have hc43 : Coprime 4 3 := coprime_of_gcd_one rfl
  exact crt_coprime_unique hc43 h4 h3

theorem prime_sq_sub_one_dvd_twenty_four {p : Nat} (hp : IsPrime p) (hgt : 3 < p) :
    Dvd 24 (p * p - 1) := by
  have ho : Odd p := odd_prime_of_gt_two hp (by omega)
  have h8 : ModEq 8 (p * p) 1 := mod_eq_of_eq (odd_sq_mod_eight_eq_one ho)
  have hnd3 : ¬ Dvd 3 p := by
    intro hd3
    cases is_prime_dvd_cases hp hd3 with
    | inl h1 => omega
    | inr h3 => omega
  have h3 : ModEq 3 (p * p) 1 := fermat_little_three hnd3
  have hc83 : Coprime 8 3 := coprime_of_gcd_one rfl
  have h24 : ModEq 24 (p * p) 1 := crt_coprime_unique hc83 h8 h3
  have hge : 1 ≤ p * p := by
    have hp1 := is_prime_one_lt hp
    have hm : 1 * 1 ≤ p * p := Nat.mul_le_mul (by omega) (by omega)
    omega
  exact dvd_diff_of_mod_eq hge h24

end Tengai.Arithmetic
