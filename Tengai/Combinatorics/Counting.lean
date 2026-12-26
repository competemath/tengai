import Tengai.Arithmetic.Divisibility

/-!
# Tengai.Combinatorics.Counting

Canonical counting & parity principles:
- Zagier's involution fixed-point parity bridge (`InvolFixedMod2`, distilled from `Tengoku v2.0.0` `competemath`)
- Finite Pigeonhole Principle on `Nat` (`pigeonhole_nat`, distilled from `Tengoku v2.0.0` `mathlib-data:exists_ne_map_eq_of_card_lt`).
-/

namespace Tengai.Combinatorics

open Tengai.Arithmetic

/-- Sealed involution fixed-point parity witness: an involution on a set of size `total` with `fixed` fixed points. -/
structure InvolFixedMod2 (total fixed : Nat) : Prop where
  private mk ::
  spec : total % 2 = fixed % 2 ∧ fixed ≤ total

theorem invol_fixed_intro {t f : Nat} (hp : t % 2 = f % 2) (hle : f ≤ t) : InvolFixedMod2 t f :=
  ⟨⟨hp, hle⟩⟩

theorem invol_fixed_refl (n : Nat) : InvolFixedMod2 n n :=
  invol_fixed_intro rfl (Nat.le_refl n)

theorem invol_fixed_le {t f : Nat} (h : InvolFixedMod2 t f) : f ≤ t :=
  h.spec.2

theorem invol_pair_step {t f : Nat} (h : InvolFixedMod2 t f) : InvolFixedMod2 (t + 2) f :=
  invol_fixed_intro (by have e := h.spec.1; omega) (by have e := h.spec.2; omega)

/-- Cross-cone bridge: an involution on an odd-sized set has an odd number of fixed points. -/
theorem invol_odd_to_odd_fixed {t f : Nat} (hi : InvolFixedMod2 t f) (ho : Odd t) : Odd f := by
  have ep := hi.spec.1
  have eo := odd_mod_two ho
  exact odd_of_mod_two (by omega)

/-- Zagier's fixed-point principle: every involution on an odd-sized set has at least one fixed point. -/
theorem invol_odd_has_fixed_point {t f : Nat} (hi : InvolFixedMod2 t f) (ho : Odd t) : 1 ≤ f := by
  have hof := invol_odd_to_odd_fixed hi ho
  have eo := odd_mod_two hof
  omega

/-- A fixed-point-free involution forces even set cardinality. -/
theorem invol_zero_fixed_even {t : Nat} (hi : InvolFixedMod2 t 0) : Even t := by
  have ep := hi.spec.1
  exact even_of_mod_two (by omega)

/-- Finite Pigeonhole Principle on `Nat`: any map from `{0, ..., n}` into `{0, ..., n - 1}` has a collision.
    Distilled from `Tengoku v2.0.0` (`mathlib-data:exists_ne_map_eq_of_card_lt`). -/
theorem pigeonhole_nat (n : Nat) (f : Nat → Nat) (hf : ∀ i : Nat, i < n + 1 → f i < n) :
    ∃ i j : Nat, i < j ∧ j < n + 1 ∧ f i = f j := by
  induction n generalizing f with
  | zero =>
    have h0 := hf 0 (by omega)
    omega
  | succ m ih =>
    if hhit : ∃ i : Nat, i < m + 1 ∧ f i = f (m + 1) then
      obtain ⟨i, hi, heq⟩ := hhit
      exact ⟨i, m + 1, hi, by omega, heq⟩
    else
      -- Define a compressed map g : {0..m} -> {0..m-1} avoiding f (m + 1)
      let c := f (m + 1)
      let g : Nat → Nat := fun i => if f i < c then f i else f i - 1
      have hg : ∀ i : Nat, i < m + 1 → g i < m := by
        intro i hi
        have hlt := hf i (by omega)
        have hne : f i ≠ c := fun eq => hhit ⟨i, hi, eq⟩
        have hclt := hf (m + 1) (by omega)
        show (if f i < c then f i else f i - 1) < m
        split
        · omega
        · omega
      obtain ⟨i, j, hij, hjm, heqg⟩ := ih g hg
      have hni : f i ≠ c := fun eq => hhit ⟨i, by omega, eq⟩
      have hnj : f j ≠ c := fun eq => hhit ⟨j, hjm, eq⟩
      have hfeq : f i = f j := by
        change (if f i < c then f i else f i - 1) = (if f j < c then f j else f j - 1) at heqg
        split at heqg
        · split at heqg
          · exact heqg
          · omega
        · split at heqg
          · omega
          · omega
      exact ⟨i, j, hij, by omega, hfeq⟩

end Tengai.Combinatorics
