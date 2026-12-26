import Tengai.Arithmetic.Parity

/-!
# Tengai.Arithmetic.Divisibility

Canonical divisibility (`Dvd`), modular congruence (`ModEq`), and coprimality (`Coprime`) APIs.
Distilled from `Tengoku v2.0.0` (`mathlib-data:Coprime.dvd_mul_left`, `gcd_eq_gcd_ab`).
-/

namespace Tengai.Arithmetic

/-- Sealed divisibility predicate: `d` divides `n`. -/
structure Dvd (d n : Nat) : Prop where
  private mk ::
  spec : n % d = 0

/-- Sealed modular congruence predicate: `a ≡ b (mod m)`. -/
structure ModEq (m a b : Nat) : Prop where
  private mk ::
  spec : a % m = b % m

/-- Sealed coprimality predicate: `Nat.gcd a b = 1`. -/
structure Coprime (a b : Nat) : Prop where
  private mk ::
  spec : Nat.gcd a b = 1

theorem dvd_of_mod_zero {d n : Nat} (h : n % d = 0) : Dvd d n :=
  ⟨h⟩

theorem dvd_mod_zero {d n : Nat} (h : Dvd d n) : n % d = 0 :=
  h.spec

theorem dvd_of_exists_mul {d n : Nat} (h : ∃ k : Nat, n = d * k) : Dvd d n := by
  obtain ⟨k, hk⟩ := h
  rw [hk]
  exact dvd_of_mod_zero (Nat.mul_mod_right d k)

theorem dvd_exists_mul {d n : Nat} (h : Dvd d n) : ∃ k : Nat, n = d * k :=
  Nat.dvd_of_mod_eq_zero (dvd_mod_zero h)

theorem dvd_refl (n : Nat) : Dvd n n :=
  dvd_of_mod_zero (Nat.mod_self n)

theorem dvd_zero (d : Nat) : Dvd d 0 :=
  dvd_of_mod_zero (Nat.zero_mod d)

theorem one_dvd (n : Nat) : Dvd 1 n :=
  dvd_of_mod_zero (Nat.mod_one n)

theorem dvd_add {d a b : Nat} (ha : Dvd d a) (hb : Dvd d b) : Dvd d (a + b) := by
  have h1 := dvd_mod_zero ha
  have h2 := dvd_mod_zero hb
  apply dvd_of_mod_zero
  rw [Nat.add_mod, h1, h2]
  exact Nat.zero_mod d

theorem dvd_add_right_of_dvd {d a b : Nat} (hab : Dvd d (a + b)) (ha : Dvd d a) : Dvd d b := by
  obtain ⟨k, hk⟩ := dvd_exists_mul hab
  obtain ⟨j, hj⟩ := dvd_exists_mul ha
  if hd0 : d = 0 then
    subst hd0
    have hb0 : b = 0 := by omega
    rw [hb0]
    exact dvd_zero 0
  else
    have hle : j ≤ k := Nat.le_of_mul_le_mul_left (by omega : d * j ≤ d * k) (by omega)
    refine dvd_of_exists_mul ⟨k - j, ?_⟩
    have hid : d * (k - j) + d * j = d * k := by
      rw [← Nat.mul_add]
      have hkj : k - j + j = k := by omega
      rw [hkj]
    omega

theorem dvd_mul_right {d a b : Nat} (ha : Dvd d a) : Dvd d (a * b) := by
  have h1 := dvd_mod_zero ha
  apply dvd_of_mod_zero
  rw [Nat.mul_mod, h1, Nat.zero_mul]
  exact Nat.zero_mod d

theorem dvd_mul_left {d a b : Nat} (hb : Dvd d b) : Dvd d (a * b) := by
  have h1 := dvd_mod_zero hb
  apply dvd_of_mod_zero
  rw [Nat.mul_mod, h1, Nat.mul_zero]
  exact Nat.zero_mod d

theorem dvd_mul_both {a b x y : Nat} (hx : Dvd a x) (hy : Dvd b y) : Dvd (a * b) (x * y) := by
  obtain ⟨jx, hjx⟩ := dvd_exists_mul hx
  obtain ⟨jy, hjy⟩ := dvd_exists_mul hy
  refine dvd_of_exists_mul ⟨jx * jy, ?_⟩
  rw [hjx, hjy]
  grind

theorem dvd_trans {a b c : Nat} (hab : Dvd a b) (hbc : Dvd b c) : Dvd a c := by
  obtain ⟨j, hj⟩ := dvd_exists_mul hab
  obtain ⟨k, hk⟩ := dvd_exists_mul hbc
  refine dvd_of_exists_mul ⟨j * k, ?_⟩
  rw [hk, hj]
  grind

theorem dvd_le_of_pos {d n : Nat} (hn : 0 < n) (hd : Dvd d n) : d ≤ n := by
  obtain ⟨k, hk⟩ := dvd_exists_mul hd
  if hk0 : k = 0 then
    rw [hk0] at hk
    omega
  else
    have h1 : 1 ≤ k := by omega
    have hm : d * 1 ≤ d * k := Nat.mul_le_mul_left d h1
    omega

theorem not_dvd_one_of_one_lt {d : Nat} (hd : 1 < d) : ¬ Dvd d 1 := by
  intro h
  have hle := dvd_le_of_pos (by omega) h
  omega

theorem even_to_dvd_two {n : Nat} (h : Even n) : Dvd 2 n :=
  dvd_of_mod_zero (even_mod_two h)

theorem dvd_two_to_even {n : Nat} (h : Dvd 2 n) : Even n :=
  even_of_mod_two (dvd_mod_zero h)

theorem mod_eq_of_eq {m a b : Nat} (h : a % m = b % m) : ModEq m a b :=
  ⟨h⟩

theorem mod_eq_val {m a b : Nat} (h : ModEq m a b) : a % m = b % m :=
  h.spec

theorem mod_eq_refl (m a : Nat) : ModEq m a a :=
  mod_eq_of_eq rfl

theorem mod_eq_symm {m a b : Nat} (h : ModEq m a b) : ModEq m b a :=
  mod_eq_of_eq (mod_eq_val h).symm

theorem mod_eq_trans {m a b c : Nat} (h1 : ModEq m a b) (h2 : ModEq m b c) : ModEq m a c :=
  mod_eq_of_eq ((mod_eq_val h1).trans (mod_eq_val h2))

theorem mod_eq_add {m a b c d : Nat} (h1 : ModEq m a b) (h2 : ModEq m c d) :
    ModEq m (a + c) (b + d) := by
  have e1 := mod_eq_val h1
  have e2 := mod_eq_val h2
  apply mod_eq_of_eq
  rw [Nat.add_mod, e1, e2, ← Nat.add_mod]

theorem mod_eq_mul {m a b c d : Nat} (h1 : ModEq m a b) (h2 : ModEq m c d) :
    ModEq m (a * c) (b * d) := by
  have e1 := mod_eq_val h1
  have e2 := mod_eq_val h2
  apply mod_eq_of_eq
  rw [Nat.mul_mod, e1, e2, ← Nat.mul_mod]

theorem mod_eq_zero_to_dvd {m n : Nat} (h : ModEq m n 0) : Dvd m n := by
  have e := mod_eq_val h
  rw [Nat.zero_mod] at e
  exact dvd_of_mod_zero e

theorem dvd_to_mod_eq_zero {m n : Nat} (h : Dvd m n) : ModEq m n 0 := by
  have e := dvd_mod_zero h
  apply mod_eq_of_eq
  rw [e, Nat.zero_mod]

theorem odd_sq_mod_eq_eight {x : Nat} (ho : Odd x) : ModEq 8 (x * x) 1 :=
  mod_eq_of_eq (odd_sq_mod_eight_eq_one ho)

theorem coprime_of_gcd_one {a b : Nat} (h : Nat.gcd a b = 1) : Coprime a b :=
  ⟨h⟩

theorem coprime_gcd_one {a b : Nat} (h : Coprime a b) : Nat.gcd a b = 1 :=
  h.spec

theorem coprime_comm {a b : Nat} (h : Coprime a b) : Coprime b a := by
  have e := coprime_gcd_one h
  rw [Nat.gcd_comm] at e
  exact coprime_of_gcd_one e

theorem coprime_one_left (n : Nat) : Coprime 1 n :=
  coprime_of_gcd_one (Nat.gcd_one_left n)

theorem coprime_one_right (n : Nat) : Coprime n 1 :=
  coprime_of_gcd_one (Nat.gcd_one_right n)

theorem coprime_self_add_one (n : Nat) : Coprime n (n + 1) := by
  apply coprime_of_gcd_one
  rw [Nat.add_comm n 1, Nat.gcd_add_self_right, Nat.gcd_one_right]

theorem coprime_add_self_right {a b : Nat} (h : Coprime a b) : Coprime b (a + b) := by
  apply coprime_of_gcd_one
  rw [Nat.gcd_add_self_right, Nat.gcd_comm]
  exact coprime_gcd_one h

theorem coprime_of_common_dvd_one {a b : Nat} (h : ∀ d : Nat, Dvd d a → Dvd d b → Dvd d 1) :
    Coprime a b := by
  have dg1 : Dvd (Nat.gcd a b) a :=
    dvd_of_mod_zero (Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left a b))
  have dg2 : Dvd (Nat.gcd a b) b :=
    dvd_of_mod_zero (Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right a b))
  have d1 := h (Nat.gcd a b) dg1 dg2
  have hle := dvd_le_of_pos (by omega) d1
  have hpos : 0 < Nat.gcd a b := by
    if hz : Nat.gcd a b = 0 then
      have he := dvd_mod_zero d1
      rw [hz] at he
      omega
    else
      omega
  exact coprime_of_gcd_one (by omega)

/-- Euclid's coprime divisibility lemma (distilled from `Tengoku v2.0.0` `mathlib-data:Coprime.dvd_mul_left`). -/
theorem coprime_dvd_of_dvd_mul_left {d a b : Nat} (hc : Coprime d a) (hd : Dvd d (a * b)) :
    Dvd d b := by
  have g1 := coprime_gcd_one hc
  have dab := dvd_exists_mul hd
  exact dvd_of_mod_zero (Nat.mod_eq_zero_of_dvd (Nat.Coprime.dvd_of_dvd_mul_left g1 dab))

/-- Coprime divisors multiply to divide a common multiple. -/
theorem coprime_mul_dvd {a b n : Nat} (hc : Coprime a b) (ha : Dvd a n) (hb : Dvd b n) :
    Dvd (a * b) n := by
  have g1 := coprime_gcd_one hc
  obtain ⟨k, hk⟩ := dvd_exists_mul ha
  have db := dvd_exists_mul hb
  rw [hk] at db
  have dk : b ∣ k := Nat.Coprime.dvd_of_dvd_mul_left (Nat.coprime_comm.mp g1) db
  obtain ⟨m, hm⟩ := dk
  rw [hm, ← Nat.mul_assoc] at hk
  exact dvd_of_exists_mul ⟨m, hk⟩

end Tengai.Arithmetic
