import Tengai.Bounds.Inequalities

/-!
# Alternate Route 2 for `Tengai.Bounds.sqrt_two_irrational_nat`: Tennenbaum's Geometric Descent

Completely avoids parity, divisibility by 2, and 2-adic valuation! Uses purely order and algebra:
if `a^2 = 2 * b^2` with `0 < b`, then `b < a < 2 * b`, and `(2 * b - a, a - b)` is a strictly
smaller positive solution (`0 < a - b < b` and `(2 * b - a)^2 = 2 * (a - b)^2`).
-/

namespace Tawatur.SqrtTwoTennenbaum

theorem tennenbaum_order_bounds {a b : Nat} (hb : 0 < b) (heq : a * a = 2 * (b * b)) :
    b < a ∧ a < 2 * b := by
  have hb2 : 0 < b * b := by
    have h1 : 1 * 1 ≤ b * b := Nat.mul_le_mul hb hb
    omega
  have hlt1 : b < a := by
    apply Classical.byContradiction
    intro hnot
    have hle : a ≤ b := by omega
    have hsq : a * a ≤ b * b := Nat.mul_le_mul hle hle
    omega
  have hlt2 : a < 2 * b := by
    apply Classical.byContradiction
    intro hnot
    have hge : 2 * b ≤ a := by omega
    have hsq : (2 * b) * (2 * b) ≤ a * a := Nat.mul_le_mul hge hge
    have h4 : (2 * b) * (2 * b) = 4 * (b * b) := by grind
    omega
  exact ⟨hlt1, hlt2⟩

theorem tennenbaum_step_eq {a b : Nat} (h1 : b < a) (h2 : a < 2 * b) (heq : a * a = 2 * (b * b)) :
    (2 * b - a) * (2 * b - a) = 2 * ((a - b) * (a - b)) := by
  let x := 2 * b - a
  let y := a - b
  have h1i : (a : Int) = (b : Int) + (y : Int) := by omega
  have h2i : (x : Int) = 2 * (b : Int) - (a : Int) := by omega
  have heqi : (a : Int) * (a : Int) = 2 * ((b : Int) * (b : Int)) := by
    have ha2 : ((a * a : Nat) : Int) = (a : Int) * (a : Int) := rfl
    have hb2 : ((b * b : Nat) : Int) = (b : Int) * (b : Int) := rfl
    have h2b2 : ((2 * (b * b) : Nat) : Int) = 2 * ((b * b : Nat) : Int) := rfl
    omega
  have h_nat : ((x * x : Nat) : Int) = ((2 * (y * y) : Nat) : Int) := by
    have hx2 : ((x * x : Nat) : Int) = (x : Int) * (x : Int) := rfl
    have hy2 : ((2 * (y * y) : Nat) : Int) = 2 * ((y : Int) * (y : Int)) := rfl
    rw [hx2, hy2]
    grind
  exact Int.ofNat.inj h_nat

theorem sqrt_two_irrational_nat (a b : Nat) (hb : 0 < b) : a * a ≠ 2 * (b * b) := by
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
    intro heq
    obtain ⟨h1, h2⟩ := tennenbaum_order_bounds hb heq
    have hstep := tennenbaum_step_eq h1 h2 heq
    exact ih (a - b) (by omega) (2 * b - a) (by omega) hstep

end Tawatur.SqrtTwoTennenbaum
