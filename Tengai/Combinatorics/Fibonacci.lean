import Tengai.Arithmetic.Divisibility

/-!
# Tengai.Combinatorics.Fibonacci

Canonical Fibonacci sequence (`fib`), Cassini's identity on `Int`, and consecutive Fibonacci coprimality.
Distilled from `Tengoku v2.0.0` (`mathlib-data:fib_add_two`).
-/

namespace Tengai.Combinatorics

open Tengai.Arithmetic

/-- Canonical Fibonacci sequence: `0, 1, 1, 2, 3, 5, 8, ...`. -/
def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)

theorem fib_zero : fib 0 = 0 := rfl
theorem fib_one : fib 1 = 1 := rfl
theorem fib_add_two (n : Nat) : fib (n + 2) = fib n + fib (n + 1) := rfl
attribute [irreducible] fib

theorem fib_two : fib 2 = 1 := by
  rw [fib_add_two, fib_zero, fib_one]

theorem fib_three : fib 3 = 2 := by
  rw [fib_add_two, fib_one, fib_two]

theorem fib_pos_of_pos {n : Nat} (hn : 0 < n) : 0 < fib n := by
  match n with
  | 0 => omega
  | 1 =>
    rw [fib_one]
    omega
  | k + 2 =>
    rw [fib_add_two]
    have h1 := fib_pos_of_pos (n := k + 1) (by omega)
    omega

/-- Cassini's identity in alternating `Int` form: `F(n+2)*F(n) - F(n+1)^2 = (-1)^(n+1)`. -/
theorem cassini_int (n : Nat) :
    ((fib (n + 2) : Int) * (fib n : Int) - (fib (n + 1) : Int) * (fib (n + 1) : Int)) *
      ((fib (n + 2) : Int) * (fib n : Int) - (fib (n + 1) : Int) * (fib (n + 1) : Int)) = 1 := by
  have hsign : ∀ k : Nat,
      (fib (k + 2) : Int) * (fib k : Int) - (fib (k + 1) : Int) * (fib (k + 1) : Int) =
      if k % 2 = 0 then (-1 : Int) else 1 := by
    intro k
    induction k with
    | zero =>
      rw [fib_two, fib_zero, fib_one]
      rfl
    | succ m ih =>
      have hf : (fib (m + 3) : Int) = (fib (m + 1) : Int) + (fib (m + 2) : Int) := by
        have h3 : fib (m + 3) = fib (m + 1) + fib (m + 2) := fib_add_two (m + 1)
        rw [h3]
        rfl
      have hstep : (fib (m + 3) : Int) * (fib (m + 1) : Int) - (fib (m + 2) : Int) * (fib (m + 2) : Int) =
          -((fib (m + 2) : Int) * (fib m : Int) - (fib (m + 1) : Int) * (fib (m + 1) : Int)) := by
        have hf2 : (fib (m + 2) : Int) = (fib m : Int) + (fib (m + 1) : Int) := by
          rw [fib_add_two]
          rfl
        rw [hf]
        grind
      rw [hstep, ih]
      split
      · split
        · omega
        · rfl
      · split
        · rfl
        · omega
  rw [hsign n]
  split
  · rfl
  · rfl

/-- Consecutive Fibonacci numbers are always coprime (Primary proof: Euclidean step induction).
    Pillar (`2/3` verified with Cassini/Bézout linear-combination route in `tawatur/`). -/
theorem fib_coprime_succ (n : Nat) : Coprime (fib n) (fib (n + 1)) := by
  induction n with
  | zero =>
    rw [fib_zero, fib_one]
    exact coprime_one_right 0
  | succ k ih =>
    rw [fib_add_two]
    exact coprime_add_self_right ih

end Tengai.Combinatorics
