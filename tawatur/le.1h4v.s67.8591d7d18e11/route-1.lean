import Tengai.Combinatorics.Graphs
import Tengai.Bounds.Inequalities

namespace Tawatur.MantelBoundsSecant

open Tengai.Combinatorics
open Tengai.Bounds

theorem secant_midpoint_am_gm (x y : Int) : 2 * (x * y) ≤ x * x + y * y := by
  have hs := secant_spec (secant_sq_am_gm x y)
  have hnn := int_sq_nonneg (x - y)
  have ham := two_mul_le_sq_add_sq x y
  omega

theorem four_ab_le_sum_sq_int (x y : Int) : 4 * (x * y) ≤ (x + y) * (x + y) := by
  have ham := secant_midpoint_am_gm x y
  have hexp : (x + y) * (x + y) = (x * x + y * y) + 2 * (x * y) := by grind
  omega

theorem four_ab_le_sum_sq_nat (a b : Nat) : 4 * (a * b) ≤ (a + b) * (a + b) := by
  have hi := four_ab_le_sum_sq_int (a : Int) (b : Int)
  have h1 : (((a + b) * (a + b) : Nat) : Int) = ((a : Int) + (b : Int)) * ((a : Int) + (b : Int)) := by grind
  have h2 : ((4 * (a * b) : Nat) : Int) = 4 * ((a : Int) * (b : Int)) := by grind
  omega

theorem bipartite_mantel_bound {v a b e : Nat} (hb : BipartiteGraph v a b e) :
    4 * e ≤ v * v := by
  have hs := bipartite_part_sum hb
  have heb := bipartite_edge_le_mul hb
  have ham := four_ab_le_sum_sq_nat a b
  rw [hs] at ham
  omega

end Tawatur.MantelBoundsSecant
