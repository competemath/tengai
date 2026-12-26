import Tengai.Combinatorics.Fibonacci

/-!
# Alternate Route 1 for `Tengai.Combinatorics.fib_coprime_succ`: Cassini-Bézout Proof

Uses Cassini's quadratic identity `(F(n+2)*F(n) - F(n+1)^2)^2 = 1` to show any common divisor `d`
of `fib n` and `fib (n + 1)` divides `1`, yielding coprimality without Euclidean descent.
-/

namespace Tawatur.FibCassini

open Tengai.Arithmetic
open Tengai.Combinatorics

theorem int_mul_dvd_one_to_nat_dvd_one {d : Nat} {k : Int} (h : (d : Int) * k = 1 ∨ (d : Int) * k = -1) :
    Dvd d 1 := by
  have hd1 : d = 1 := by
    cases h with
    | inl hp =>
      if hd0 : d = 0 then
        rw [hd0] at hp
        omega
      else if hd2 : 2 ≤ d then
        if hk0 : k ≤ 0 then
          have hle : (d : Int) * k ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hk0
          omega
        else
          have hge : (2 : Int) * 1 ≤ (d : Int) * k := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
          omega
      else
        omega
    | inr hn =>
      if hd0 : d = 0 then
        rw [hd0] at hn
        omega
      else if hd2 : 2 ≤ d then
        if hk0 : 0 ≤ k then
          have hge : 0 ≤ (d : Int) * k := Int.mul_nonneg (by omega) hk0
          omega
        else
          have hge : (2 : Int) * 1 ≤ (d : Int) * (-k) := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
          have hneg : (d : Int) * (-k) = -((d : Int) * k) := by grind
          omega
      else
        omega
  rw [hd1]
  exact dvd_refl 1

theorem cassini_unit_cases (n : Nat) :
    (fib (n + 2) : Int) * (fib n : Int) - (fib (n + 1) : Int) * (fib (n + 1) : Int) = 1 ∨
      (fib (n + 2) : Int) * (fib n : Int) - (fib (n + 1) : Int) * (fib (n + 1) : Int) = -1 := by
  have hsq := cassini_int n
  let u : Int := (fib (n + 2) : Int) * (fib n : Int) - (fib (n + 1) : Int) * (fib (n + 1) : Int)
  have hu : u * u = 1 := hsq
  have hfac : (u - 1) * (u + 1) = 0 := by grind
  cases Int.mul_eq_zero.mp hfac with
  | inl h1 => exact Or.inl (by omega)
  | inr h2 => exact Or.inr (by omega)

theorem fib_coprime_succ (n : Nat) : Coprime (fib n) (fib (n + 1)) := by
  apply coprime_of_common_dvd_one
  intro d hd0 hd1
  obtain ⟨q0, hq0⟩ := dvd_exists_mul hd0
  obtain ⟨q1, hq1⟩ := dvd_exists_mul hd1
  have hunit := cassini_unit_cases n
  have hlin : (fib (n + 2) : Int) * (fib n : Int) - (fib (n + 1) : Int) * (fib (n + 1) : Int) =
      (d : Int) * ((fib (n + 2) : Int) * (q0 : Int) - (fib (n + 1) : Int) * (q1 : Int)) := by
    have e0 : (fib n : Int) = (d : Int) * (q0 : Int) := by rw [hq0]; rfl
    have e1 : (fib (n + 1) : Int) = (d : Int) * (q1 : Int) := by rw [hq1]; rfl
    rw [e0, e1]
    grind
  rw [hlin] at hunit
  exact int_mul_dvd_one_to_nat_dvd_one hunit

end Tawatur.FibCassini
