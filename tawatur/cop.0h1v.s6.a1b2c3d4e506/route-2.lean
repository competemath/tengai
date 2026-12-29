import Tengai.Algebra.Matrices2

namespace Tawatur.FibMat2Det

open Tengai.Arithmetic
open Tengai.Combinatorics
open Tengai.Algebra

def qStepMat : Mat2 := ⟨1, 1, 1, 0⟩

def qPowMat : Nat → Mat2
  | 0 => idM2
  | n + 1 => mulM2 qStepMat (qPowMat n)

theorem det2_qstep_sq : det2 qStepMat * det2 qStepMat = 1 := by
  rw [det2_def]
  decide

theorem det2_qpow_sq_one (n : Nat) : det2 (qPowMat n) * det2 (qPowMat n) = 1 := by
  induction n with
  | zero =>
    change det2 idM2 * det2 idM2 = 1
    rw [det2_id]
    decide
  | succ k ih =>
    change det2 (mulM2 qStepMat (qPowMat k)) * det2 (mulM2 qStepMat (qPowMat k)) = 1
    rw [det2_mul]
    have hq := det2_qstep_sq
    grind

theorem qpow_succ_entries (k : Nat) :
    qPowMat (k + 1) = ⟨(fib (k + 2) : Int), (fib (k + 1) : Int), (fib (k + 1) : Int), (fib k : Int)⟩ := by
  induction k with
  | zero =>
    change mulM2 qStepMat idM2 = _
    rw [mul_id_m2_right, fib_zero, fib_one, fib_two]
    rfl
  | succ m ih =>
    change mulM2 qStepMat (qPowMat (m + 1)) = _
    rw [ih, mul_m2_def]
    have h3eq : m + 1 + 2 = m + 3 := by omega
    have h2eq : m + 1 + 1 = m + 2 := by omega
    rw [h3eq, h2eq]
    have hf3 : fib (m + 3) = fib (m + 1) + fib (m + 2) := fib_add_two (m + 1)
    have hf2 : fib (m + 2) = fib m + fib (m + 1) := fib_add_two m
    exact mat2_ext (by dsimp [qStepMat]; omega) (by dsimp [qStepMat]; omega)
      (by dsimp [qStepMat]; omega) (by dsimp [qStepMat]; omega)

theorem gcd_one_of_int_linear_unit {a b : Nat} {u v : Int}
    (hsq : ((a : Int) * u - (b : Int) * v) * ((a : Int) * u - (b : Int) * v) = 1) :
    Nat.gcd a b = 1 := by
  let g := Nat.gcd a b
  obtain ⟨qa, hqa⟩ := Nat.gcd_dvd_left a b
  obtain ⟨qb, hqb⟩ := Nat.gcd_dvd_right a b
  let w : Int := (qa : Int) * u - (qb : Int) * v
  have hfac : (a : Int) * u - (b : Int) * v = (g : Int) * w := by
    have ea : (a : Int) = (g : Int) * (qa : Int) := by rw [hqa]; rfl
    have eb : (b : Int) = (g : Int) * (qb : Int) := by rw [hqb]; rfl
    rw [ea, eb]; grind
  rw [hfac] at hsq
  if hg0 : g = 0 then
    rw [hg0] at hsq; omega
  else if hg2 : 2 ≤ g then
    have hw2 : 0 ≤ w * w := if hw : 0 ≤ w then Int.mul_nonneg hw hw else by
      have hn : 0 ≤ -w := by omega
      have hm := Int.mul_nonneg hn hn
      have he : (-w) * (-w) = w * w := by grind
      omega
    if hw0 : w * w = 0 then
      have hz : ((g : Int) * w) * ((g : Int) * w) = ((g : Int) * (g : Int)) * (w * w) := by grind
      rw [hz, hw0] at hsq; omega
    else
      have hg2_ge4 : (4 : Int) ≤ (g : Int) * (g : Int) := by
        have hd : 0 ≤ ((g : Int) - 2) * ((g : Int) + 2) := Int.mul_nonneg (by omega) (by omega)
        have he : ((g : Int) - 2) * ((g : Int) + 2) = (g : Int) * (g : Int) - 4 := by grind
        omega
      have hprod_ge4 : (4 : Int) ≤ ((g : Int) * (g : Int)) * (w * w) := by
        have hd : 0 ≤ ((g : Int) * (g : Int)) * (w * w - 1) := Int.mul_nonneg (by omega) (by omega)
        have he : ((g : Int) * (g : Int)) * (w * w - 1) =
            ((g : Int) * (g : Int)) * (w * w) - (g : Int) * (g : Int) := by grind
        omega
      have hz : ((g : Int) * w) * ((g : Int) * w) = ((g : Int) * (g : Int)) * (w * w) := by grind
      omega
  else
    omega

theorem fib_coprime_succ (n : Nat) : Coprime (fib n) (fib (n + 1)) := by
  match n with
  | 0 =>
    rw [fib_zero, fib_one]
    exact coprime_one_right 0
  | k + 1 =>
    apply coprime_of_gcd_one
    have hdet := det2_qpow_sq_one (k + 1)
    rw [qpow_succ_entries k, det2_def] at hdet
    dsimp only at hdet
    rw [Nat.gcd_comm]
    exact gcd_one_of_int_linear_unit hdet

end Tawatur.FibMat2Det
