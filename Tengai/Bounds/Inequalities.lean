import Tengai.Arithmetic.Parity
import Tengai.Algebra.Gaussian

/-!
# Tengai.Bounds.Inequalities

Discrete convexity (`SecantBound`), AM-GM, FormalBook's `a * b ≤ (a + b)^2 / 4`,
2D Cauchy-Schwarz (`cauchy_schwarz_two`, Landmark `2/3` with Lagrange & quadratic-discriminant routes),
and the Gold Pillar theorem `sqrt_two_irrational_nat` (Irrationality of `√2`, `3/3` independent proofs
with parity descent, 2-adic valuation parity, and Tennenbaum's geometric `(2b - a, a - b)` descent!).
Distilled from `Tengoku v2.0.0` (`formalbook:cauchy_schwarz_inequality`, `formalbook:nat_mul_le_sq_div4`,
`mathlib-numbertheory:irrational_sqrt_two` / Wiedijk #1).
-/

namespace Tengai.Bounds

open Tengai.Arithmetic
open Tengai.Algebra

/-- Sealed discrete convexity predicate: `2 * y1 ≤ y0 + y2`. -/
structure SecantBound (y0 y1 y2 : Int) : Prop where
  private mk ::
  spec : 2 * y1 ≤ y0 + y2

theorem secant_intro {y0 y1 y2 : Int} (h : 2 * y1 ≤ y0 + y2) : SecantBound y0 y1 y2 :=
  ⟨h⟩

theorem secant_spec {y0 y1 y2 : Int} (h : SecantBound y0 y1 y2) : 2 * y1 ≤ y0 + y2 :=
  h.spec

theorem secant_refl (y : Int) : SecantBound y y y :=
  secant_intro (by omega)

theorem secant_add {a0 a1 a2 b0 b1 b2 : Int}
    (ha : SecantBound a0 a1 a2) (hb : SecantBound b0 b1 b2) :
    SecantBound (a0 + b0) (a1 + b1) (a2 + b2) := by
  have ea := secant_spec ha
  have eb := secant_spec hb
  exact secant_intro (by omega)

theorem secant_scale_nonneg {c a0 a1 a2 : Int} (hc : 0 ≤ c) (ha : SecantBound a0 a1 a2) :
    SecantBound (c * a0) (c * a1) (c * a2) := by
  have ea := secant_spec ha
  have hdiff : 0 ≤ a2 + a0 - 2 * a1 := by omega
  have hm : 0 ≤ c * (a2 + a0 - 2 * a1) := Int.mul_nonneg hc hdiff
  have hexp : c * (a2 + a0 - 2 * a1) = c * a2 + c * a0 - 2 * (c * a1) := by grind
  exact secant_intro (by omega)

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  if h : 0 ≤ x then
    exact Int.mul_nonneg h h
  else
    have hn : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    have heq : (-x) * (-x) = x * x := by grind
    omega

/-- AM-GM on integers: `2 * (a * b) ≤ a * a + b * b`. -/
theorem two_mul_le_sq_add_sq (a b : Int) : 2 * (a * b) ≤ a * a + b * b := by
  have h := int_sq_nonneg (a - b)
  have hexp : (a - b) * (a - b) = a * a + b * b - 2 * (a * b) := by grind
  omega

/-- Squares form a discrete convex secant over their product (`SecantBound`). -/
theorem secant_sq_am_gm (a b : Int) : SecantBound (a * a) (a * b) (b * b) :=
  secant_intro (by have h := two_mul_le_sq_add_sq a b; omega)

/-- FormalBook's Mantel inequality helper: `a * b ≤ (a + b)^2 / 4` on `Nat`.
    Distilled from `Tengoku v2.0.0` (`formalbook:nat_mul_le_sq_div4`). -/
theorem nat_mul_le_sq_div_four (a b : Nat) : a * b ≤ (a + b) * (a + b) / 4 := by
  have h4 : 4 * (a * b) ≤ (a + b) * (a + b) := by
    have hi := two_mul_le_sq_add_sq (a : Int) (b : Int)
    have h1 : (a : Int) * (a : Int) + (b : Int) * (b : Int) + 2 * ((a : Int) * (b : Int)) =
        ((a + b : Nat) : Int) * ((a + b : Nat) : Int) := by grind
    have h4i : 4 * ((a : Int) * (b : Int)) ≤ ((a + b : Nat) : Int) * ((a + b : Nat) : Int) := by omega
    omega
  omega

/-- Lagrange's 2D identity: `(ac + bd)^2 + (ad - bc)^2 = (a^2 + b^2)(c^2 + d^2)`. -/
theorem lagrange_two_identity (a b c d : Int) :
    (a * c + b * d) * (a * c + b * d) + (a * d - b * c) * (a * d - b * c) =
      (a * a + b * b) * (c * c + d * d) := by
  grind

/-- 2D Cauchy-Schwarz inequality (Primary proof: Lagrange's identity + `int_sq_nonneg`).
    Landmark (`2/3` verified with non-negative quadratic discriminant route in `tawatur/`).
    Distilled from `Tengoku v2.0.0` (`formalbook:cauchy_schwarz_inequality`). -/
theorem cauchy_schwarz_two (a b c d : Int) :
    (a * c + b * d) * (a * c + b * d) ≤ (a * a + b * b) * (c * c + d * d) := by
  have hid := lagrange_two_identity a b c d
  have hnn := int_sq_nonneg (a * d - b * c)
  omega

/-- Cross-cone bridge (Algebra × Bounds): witnesses of a sum of two squares satisfy the AM-GM secant bound. -/
theorem sum_two_sq_am_gm_secant (a b : Nat) :
    SecantBound ((a * a : Nat) : Int) ((a * b : Nat) : Int) ((b * b : Nat) : Int) := by
  have h := secant_sq_am_gm (a : Int) (b : Int)
  have e1 : ((a * a : Nat) : Int) = (a : Int) * (a : Int) := rfl
  have e2 : ((a * b : Nat) : Int) = (a : Int) * (b : Int) := rfl
  have e3 : ((b * b : Nat) : Int) = (b : Int) * (b : Int) := rfl
  rw [e1, e2, e3]
  exact h

/-- Irrationality of `√2` in integer form: `a^2 ≠ 2 * b^2` for all `0 < b`.
    Primary proof: infinite parity descent on `a` using `even_of_even_sq`.
    Gold Pillar (`3/3` independent proofs with 2-adic valuation parity and Tennenbaum's geometric
    `(2b - a, a - b)` descent in `tawatur/`).
    Distilled from `Tengoku v2.0.0` (`mathlib-numbertheory:irrational_sqrt_two` / Wiedijk #1). -/
theorem sqrt_two_irrational_nat (a b : Nat) (hb : 0 < b) : a * a ≠ 2 * (b * b) := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    intro heq
    have ha_sq_even : Even (a * a) := by
      rw [heq]
      exact even_two_mul (b * b)
    have ha_even : Even a := even_of_even_sq ha_sq_even
    obtain ⟨k, hk⟩ := even_exists_double ha_even
    have hb_sq_eq : b * b = 2 * (k * k) := by
      rw [hk] at heq
      grind
    have hk_pos : 0 < k := by
      if hk0 : k = 0 then
        rw [hk0] at hb_sq_eq
        have hb0 : b = 0 := by
          if hz : b = 0 then exact hz
          else
            have h1 : 1 * 1 ≤ b * b := Nat.mul_le_mul (by omega) (by omega)
            omega
        omega
      else
        omega
    have hlt : b < a := by
      if hge : a ≤ b then
        have hsq_le : a * a ≤ b * b := Nat.mul_le_mul hge hge
        have hb2 : 1 * 1 ≤ b * b := Nat.mul_le_mul (by omega) (by omega)
        omega
      else
        omega
    exact ih b hlt k hk_pos hb_sq_eq

end Tengai.Bounds
