import Tengai.Combinatorics.Graphs
import Tengai.Bounds.ConvexOptimization

namespace Tawatur.MantelBregmanMidpoint

open Tengai.Combinatorics
open Tengai.Bounds

theorem sum_sq_sub_four_prod_eq_bregman (x y : Int) :
    (x + y) * (x + y) = 4 * (x * y) + bregmanSq x y := by
  rw [bregman_sq_def]
  grind

theorem nat_prod_bregman_bound (a b : Nat) : 4 * (a * b) ≤ (a + b) * (a + b) := by
  have hid := sum_sq_sub_four_prod_eq_bregman (a : Int) (b : Int)
  have hnn := bregman_sq_nonneg (a : Int) (b : Int)
  have h1 : (((a + b) * (a + b) : Nat) : Int) = ((a : Int) + (b : Int)) * ((a : Int) + (b : Int)) := by grind
  have h2 : ((4 * (a * b) : Nat) : Int) = 4 * ((a : Int) * (b : Int)) := by grind
  omega

theorem bipartite_mantel_bound {v a b e : Nat} (hb : BipartiteGraph v a b e) :
    4 * e ≤ v * v := by
  have hs := bipartite_part_sum hb
  have heb := bipartite_edge_le_mul hb
  have hbm := nat_prod_bregman_bound a b
  rw [hs] at hbm
  omega

end Tawatur.MantelBregmanMidpoint
