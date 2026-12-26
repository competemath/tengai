import Tengai.Arithmetic.Primes

/-!
# Alternate Route 2 for `Tengai.Arithmetic.exists_prime_gt`: Unbounded List of Distinct Primes

Constructs arbitrarily long duplicate-free lists of primes by multiplying the list (`listProd L + 1`)
without factorials, Fermat numbers, or `pigeonhole_nat`, then proves that any list of `n + 2`
pairwise-distinct naturals must contain an element strictly greater than `n`.
-/

namespace Tawatur.PrimesListProd

open Tengai.Arithmetic

def listProd : List Nat → Nat
  | [] => 1
  | x :: xs => x * listProd xs

theorem list_prod_pos (L : List Nat) (hpos : ∀ x ∈ L, 0 < x) : 0 < listProd L := by
  induction L with
  | nil => exact Nat.zero_lt_one
  | cons x xs ih =>
    change 0 < x * listProd xs
    have hx : 0 < x := hpos x (List.mem_cons_self ..)
    have hxs : 0 < listProd xs := ih (fun y hy => hpos y (List.mem_cons_of_mem x hy))
    have h1 : 1 * 1 ≤ x * listProd xs := Nat.mul_le_mul hx hxs
    omega

theorem mem_dvd_list_prod {p : Nat} {L : List Nat} (hp : p ∈ L) : Dvd p (listProd L) := by
  induction L with
  | nil => cases hp
  | cons x xs ih =>
    change Dvd p (x * listProd xs)
    cases hp with
    | head => exact dvd_mul_right (dvd_refl p)
    | tail _ htail => exact dvd_mul_left (ih htail)

theorem exists_prime_not_mem (L : List Nat) (hL : ∀ x ∈ L, IsPrime x) :
    ∃ p : Nat, IsPrime p ∧ p ∉ L := by
  have hpos : 0 < listProd L := list_prod_pos L (fun x hx => is_prime_pos (hL x hx))
  obtain ⟨p, hp, hpd⟩ := exists_prime_dvd (n := listProd L + 1) (by omega)
  refine ⟨p, hp, ?_⟩
  intro hmem
  have hpl : Dvd p (listProd L) := mem_dvd_list_prod hmem
  have hp1 : Dvd p 1 := dvd_add_right_of_dvd hpd hpl
  exact not_dvd_one_of_one_lt (is_prime_one_lt hp) hp1

theorem exists_nodup_prime_list (k : Nat) :
    ∃ L : List Nat, L.length = k ∧ L.Nodup ∧ ∀ p ∈ L, IsPrime p := by
  induction k with
  | zero =>
    exact ⟨[], rfl, List.nodup_nil, fun _ h => nomatch h⟩
  | succ m ih =>
    obtain ⟨L, hlen, hnd, hpr⟩ := ih
    obtain ⟨p, hp, hnot⟩ := exists_prime_not_mem L hpr
    refine ⟨p :: L, by simp [hlen], List.nodup_cons.mpr ⟨hnot, hnd⟩, ?_⟩
    intro q hq
    cases hq with
    | head => exact hp
    | tail _ ht => exact hpr q ht

theorem nodup_filter_pred (p : Nat → Bool) : ∀ L : List Nat, L.Nodup → (L.filter p).Nodup := by
  intro L
  induction L with
  | nil =>
    intro _
    exact List.nodup_nil
  | cons x xs ih =>
    intro hnd
    have h1 := List.nodup_cons.mp hnd
    rw [List.filter_cons]
    cases hpx : p x with
    | false => exact ih h1.2
    | true =>
      refine List.nodup_cons.mpr ⟨?_, ih h1.2⟩
      intro hmem
      exact h1.1 (List.mem_filter.mp hmem).1

theorem filter_drop_le_one (val : Nat) :
    ∀ L : List Nat, L.Nodup → L.length ≤ (L.filter (fun y => decide (y ≠ val))).length + 1 := by
  intro L
  induction L with
  | nil =>
    intro _
    exact Nat.zero_le 1
  | cons x xs ihs =>
    intro hnd
    have h1 := List.nodup_cons.mp hnd
    have hx_not : x ∉ xs := h1.1
    have hnd_xs : xs.Nodup := h1.2
    if hxm : x = val then
      have hfilt_eq : xs.filter (fun y => decide (y ≠ val)) = xs := by
        apply List.filter_eq_self.mpr
        intro y hy
        have hyne : y ≠ val := fun heq => hx_not (by rw [hxm, ← heq]; exact hy)
        exact decide_eq_true hyne
      have hbf : decide (x ≠ val) = false := decide_eq_false (fun hne => hne hxm)
      rw [List.filter_cons, hbf, hfilt_eq, List.length_cons]
      exact Nat.le_refl (xs.length + 1)
    else
      have hbt : decide (x ≠ val) = true := decide_eq_true hxm
      have hfilt : (x :: xs).filter (fun y => decide (y ≠ val)) = x :: xs.filter (fun y => decide (y ≠ val)) := by
        rw [List.filter_cons, hbt]; rfl
      have hsub := ihs hnd_xs
      rw [hfilt, List.length_cons, List.length_cons]
      omega

theorem nodup_length_le_bound (b : Nat) :
    ∀ L : List Nat, L.Nodup → (∀ x ∈ L, x ≤ b) → L.length ≤ b + 1 := by
  induction b with
  | zero =>
    intro L hnd hle
    match L with
    | [] => exact Nat.zero_le 1
    | [_] => exact Nat.le_refl 1
    | x :: y :: rest =>
      have hx : x ≤ 0 := hle x (List.mem_cons_self ..)
      have hy : y ≤ 0 := hle y (List.mem_cons_of_mem x (List.mem_cons_self ..))
      have hxy : x = y := by omega
      have hnx : x ∉ y :: rest := (List.nodup_cons.mp hnd).1
      exact False.elim (hnx (by rw [hxy]; exact List.mem_cons_self ..))
  | succ m ih =>
    intro L hnd hle
    let L' := L.filter (fun x => decide (x ≠ m + 1))
    have hnd' : L'.Nodup := nodup_filter_pred _ L hnd
    have hle' : ∀ x ∈ L', x ≤ m := by
      intro x hx
      have hm := List.mem_filter.mp hx
      have hxm : x ≤ m + 1 := hle x hm.1
      have hne : x ≠ m + 1 := of_decide_eq_true hm.2
      omega
    have hlen' : L'.length ≤ m + 1 := ih L' hnd' hle'
    have hdrop : L.length ≤ L'.length + 1 := filter_drop_le_one (m + 1) L hnd
    omega

theorem exists_prime_gt (n : Nat) : ∃ p : Nat, IsPrime p ∧ n < p := by
  obtain ⟨L, hlen, hnd, hpr⟩ := exists_nodup_prime_list (n + 2)
  apply Classical.byContradiction
  intro hno
  have hle : ∀ x ∈ L, x ≤ n := by
    intro x hx
    apply Classical.byContradiction
    intro hnot
    exact hno ⟨x, hpr x hx, by omega⟩
  have hbound := nodup_length_le_bound n L hnd hle
  omega

end Tawatur.PrimesListProd
