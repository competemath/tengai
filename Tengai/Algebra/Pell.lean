import Tengai.Algebra.Gaussian

/-!
# Tengai.Algebra.Pell

Pell equation composition (`PellPair`, `mulPell`, `IsPell`), modular and parity bridges into `DiffTwoSq`,
and Pythagorean triples (`PythagoreanTriple`, Euclid's parametrization).
Distilled from `Tengoku v2.0.0` (`competemath:pell_step_preserves`, `mathlib-numbertheory:pell_dioph`,
`mathlib-numbertheory:PythagoreanTriple`).
-/

namespace Tengai.Algebra

open Tengai.Arithmetic

/-- Integer pair `(x, y)` representing a solution to Pell's equation `x^2 - d * y^2 = 1`. -/
structure PellPair where
  x : Int
  y : Int

/-- Multiplicative composition law on Pell pairs for parameter `d`. -/
def mulPell (d : Int) (p q : PellPair) : PellPair :=
  ⟨p.x * q.x + d * p.y * q.y, p.x * q.y + p.y * q.x⟩

theorem mul_pell_x (d : Int) (p q : PellPair) : (mulPell d p q).x = p.x * q.x + d * p.y * q.y := rfl
theorem mul_pell_y (d : Int) (p q : PellPair) : (mulPell d p q).y = p.x * q.y + p.y * q.x := rfl

attribute [irreducible] mulPell

/-- Sealed Pell solution predicate: `p.x^2 - d * p.y^2 = 1`. -/
structure IsPell (d : Int) (p : PellPair) : Prop where
  private mk ::
  spec : p.x * p.x - d * p.y * p.y = 1

/-- Sealed Pythagorean triple predicate: `a^2 + b^2 = c^2`. -/
structure PythagoreanTriple (a b c : Nat) : Prop where
  private mk ::
  spec : a * a + b * b = c * c

theorem pell_trivial (d : Int) : IsPell d ⟨1, 0⟩ :=
  ⟨by grind⟩

/-- Pell solution composition closure (distilled from `Tengoku v2.0.0` `competemath:pell_step_preserves`). -/
theorem pell_mul_closed {d : Int} {p q : PellPair} (hp : IsPell d p) (hq : IsPell d q) :
    IsPell d (mulPell d p q) := by
  refine ⟨?_⟩
  rw [mul_pell_x, mul_pell_y]
  have ep := hp.spec
  have eq := hq.spec
  grind

/-- Cross-cone bridge (Algebra × Arithmetic): Pell x-coordinate squared is congruent to 1 modulo `d`. -/
theorem pell_sq_mod_eq_one {d : Nat} {p : PellPair} (hp : IsPell (d : Int) p) :
    ModEq d (p.x.natAbs * p.x.natAbs) 1 := by
  have ep := hp.spec
  have hx := nat_abs_sq_eq p.x
  have hy := nat_abs_sq_eq p.y
  have hd_mul : ((d * (p.y.natAbs * p.y.natAbs) : Nat) : Int) =
      (d : Int) * ((p.y.natAbs * p.y.natAbs : Nat) : Int) := rfl
  have hassoc : (d : Int) * p.y * p.y = (d : Int) * (p.y * p.y) := by grind
  rw [hy, ← hassoc] at hd_mul
  have hsq : p.x.natAbs * p.x.natAbs = 1 + d * (p.y.natAbs * p.y.natAbs) := by omega
  apply mod_eq_of_eq
  rw [hsq, Nat.add_mul_mod_self_left]

/-- Cross-cone bridge: for even parameter `d`, every Pell solution has odd `|x|`. -/
theorem pell_even_d_odd_x {d : Nat} {p : PellPair} (hp : IsPell (d : Int) p) (hd : Even d) :
    Odd p.x.natAbs := by
  have ep := hp.spec
  have ed := even_mod_two hd
  have hx := nat_abs_sq_eq p.x
  have hy := nat_abs_sq_eq p.y
  have hd_mul : ((d * (p.y.natAbs * p.y.natAbs) : Nat) : Int) =
      (d : Int) * ((p.y.natAbs * p.y.natAbs : Nat) : Int) := rfl
  have hassoc : (d : Int) * p.y * p.y = (d : Int) * (p.y * p.y) := by grind
  rw [hy, ← hassoc] at hd_mul
  have hsq : p.x.natAbs * p.x.natAbs = 1 + d * (p.y.natAbs * p.y.natAbs) := by omega
  have h2 := sq_mod_two_eq p.x.natAbs
  have hdm : (d * (p.y.natAbs * p.y.natAbs)) % 2 = 0 := by
    rw [Nat.mul_mod, ed, Nat.zero_mul]
  have hm1 : (1 + d * (p.y.natAbs * p.y.natAbs)) % 2 = 1 := by
    rw [Nat.add_mod, hdm]
  rw [hsq] at h2
  exact odd_of_mod_two (h2.symm.trans hm1)

/-- Cross-cone bridge: for even `d`, every Pell solution's `|x|` is a difference of two squares. -/
theorem pell_even_d_is_diff_two_sq {d : Nat} {p : PellPair} (hp : IsPell (d : Int) p) (hd : Even d) :
    DiffTwoSq p.x.natAbs :=
  diff_two_sq_of_odd (pell_even_d_odd_x hp hd)

theorem pythagorean_intro {a b c : Nat} (h : a * a + b * b = c * c) : PythagoreanTriple a b c :=
  ⟨h⟩

theorem pythagorean_comm {a b c : Nat} (h : PythagoreanTriple a b c) : PythagoreanTriple b a c :=
  ⟨by have e := h.spec; omega⟩

theorem pythagorean_to_sum_two_sq {a b c : Nat} (h : PythagoreanTriple a b c) :
    SumTwoSq (c * c) := by
  have e := h.spec
  rw [← e]
  exact sum_two_sq_intro a b

/-- Euclid's parametrization generates Pythagorean triples for all `n ≤ m`.
    Distilled from `Tengoku v2.0.0` (`mathlib-numbertheory:PythagoreanTriple`). -/
theorem pythagorean_euclid_param {m n : Nat} (hle : n ≤ m) :
    PythagoreanTriple (m * m - n * n) (2 * m * n) (m * m + n * n) := by
  refine ⟨?_⟩
  let d := m - n
  have hm : m = n + d := by omega
  have hsq_le : n * n ≤ m * m := Nat.mul_le_mul hle hle
  have hdiff : (m * m - n * n) + n * n = m * m := by omega
  have hsub : m * m - n * n = 2 * n * d + d * d := by
    rw [hm] at hdiff
    grind
  rw [hsub, hm]
  grind

end Tengai.Algebra
