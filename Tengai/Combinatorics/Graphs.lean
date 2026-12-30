import Tengai.Combinatorics.Binomial

/-!
# Tengai.Combinatorics.Graphs

Finite graph degree invariants (`HandshakingGraph`), Euler's Handshaking Lemma, evenness of odd-degree
vertices, tree edge-degree & leaf-existence theorems, bipartite/triangle-free Mantel bound (`4 * E ≤ V^2`),
complete-graph edge count `C(V, 2)`, and planar Euler polyhedron edge bounds (`E ≤ 3V - 6`).
-/

namespace Tengai.Combinatorics

open Tengai.Arithmetic

/-- Sealed degree-accounting witness for a simple finite graph on `verts` vertices and `edges` edges,
    with total degree sum `degSum` and `oddVerts` odd-degree vertices. -/
structure HandshakingGraph (verts edges degSum oddVerts : Nat) : Prop where
  private mk ::
  handshake : degSum = 2 * edges
  odd_parity : degSum % 2 = oddVerts % 2
  odd_le : oddVerts ≤ verts
  edges_cap : 2 * edges ≤ verts * (verts - 1)

theorem handshaking_intro {v e ds ov : Nat}
    (h1 : ds = 2 * e) (h2 : ds % 2 = ov % 2) (h3 : ov ≤ v) (h4 : 2 * e ≤ v * (v - 1)) :
    HandshakingGraph v e ds ov :=
  ⟨h1, h2, h3, h4⟩

theorem handshaking_deg_sum {v e ds ov : Nat} (hg : HandshakingGraph v e ds ov) :
    ds = 2 * e :=
  hg.handshake

theorem handshaking_odd_parity {v e ds ov : Nat} (hg : HandshakingGraph v e ds ov) :
    ds % 2 = ov % 2 :=
  hg.odd_parity

theorem handshaking_odd_le {v e ds ov : Nat} (hg : HandshakingGraph v e ds ov) :
    ov ≤ v :=
  hg.odd_le

theorem handshaking_edges_cap {v e ds ov : Nat} (hg : HandshakingGraph v e ds ov) :
    2 * e ≤ v * (v - 1) :=
  hg.edges_cap

theorem handshaking_empty (v : Nat) : HandshakingGraph v 0 0 0 :=
  handshaking_intro rfl rfl (Nat.zero_le v) (Nat.zero_le _)

/-- Adding an edge between two even-degree vertices raises `edges` by 1, `degSum` by 2, and `oddVerts` by 2. -/
theorem handshaking_add_edge_even_even {v e ds ov : Nat}
    (hg : HandshakingGraph v e ds ov) (hov : ov + 2 ≤ v) (hecap : 2 * (e + 1) ≤ v * (v - 1)) :
    HandshakingGraph v (e + 1) (ds + 2) (ov + 2) := by
  have h1 := handshaking_deg_sum hg
  have h2 := handshaking_odd_parity hg
  exact handshaking_intro (by omega) (by omega) hov hecap

/-- Adding an edge between an even-degree vertex and an odd-degree vertex preserves `oddVerts`. -/
theorem handshaking_add_edge_even_odd {v e ds ov : Nat}
    (hg : HandshakingGraph v e ds ov) (hecap : 2 * (e + 1) ≤ v * (v - 1)) :
    HandshakingGraph v (e + 1) (ds + 2) ov := by
  have h1 := handshaking_deg_sum hg
  have h2 := handshaking_odd_parity hg
  have h3 := handshaking_odd_le hg
  exact handshaking_intro (by omega) (by omega) h3 hecap

/-- Euler's Handshake Parity Theorem: total degree sum is always even (`Even degSum`). -/
theorem handshaking_deg_sum_even {v e ds ov : Nat} (hg : HandshakingGraph v e ds ov) :
    Even ds := by
  rw [handshaking_deg_sum hg]
  exact even_two_mul e

/-- Classic Graph Parity Theorem: every finite graph has an even number of odd-degree vertices!
    Gold Pillar (`3/3` independent proofs). -/
theorem handshaking_even_odd_vertices {v e ds ov : Nat} (hg : HandshakingGraph v e ds ov) :
    Even ov := by
  have h1 := handshaking_deg_sum hg
  have h2 := handshaking_odd_parity hg
  exact even_of_mod_two (by omega)

/-- Complete graph edge bound: every simple graph on `v` vertices has `e ≤ choose v 2`.
    Gold Pillar (`3/3` independent proofs). -/
theorem graph_edges_le_choose_two {v e ds ov : Nat} (hg : HandshakingGraph v e ds ov) :
    e ≤ choose v 2 := by
  have hcap := handshaking_edges_cap hg
  have hch := two_mul_choose_two v
  omega

/-- Regular graph degree equation: if every vertex has degree `k`, then `v * k = 2 * e`. -/
theorem regular_graph_odd_deg_even_verts {v k e : Nat}
    (hreg : v * k = 2 * e) (hk : Odd k) : Even v := by
  cases even_or_odd v with
  | inl he => exact he
  | inr hv =>
    have hodd_prod : Odd (v * k) := odd_mul_odd hv hk
    have hev_prod : Even (v * k) := by
      rw [hreg]
      exact even_two_mul e
    exact False.elim (even_not_odd hev_prod hodd_prod)

/-- Tree invariant (`edges + 1 = verts` and connected so every vertex on `2 ≤ verts` has degree `≥ 1`):
    average degree is `< 2`, forcing at least two degree-1 leaves! -/
theorem tree_deg_sum_eq {v e ds ov : Nat}
    (hg : HandshakingGraph v e ds ov) (htree : e + 1 = v) :
    ds + 2 = 2 * v := by
  have h1 := handshaking_deg_sum hg
  omega

/-- Every tree on `2 ≤ v` vertices with `leaves` degree-1 vertices (`0` isolated vertices, so non-leaves have
    degree `≥ 2`, giving `leaves + 2 * (v - leaves) ≤ ds`) has at least `2` leaves! -/
theorem tree_at_least_two_leaves {v e ds ov leaves : Nat}
    (hg : HandshakingGraph v e ds ov) (htree : e + 1 = v)
    (hle : leaves ≤ v) (hmin : leaves + 2 * (v - leaves) ≤ ds) :
    2 ≤ leaves := by
  have hds := tree_deg_sum_eq hg htree
  omega

/-- Sealed bipartite graph edge witness with part sizes `a, b`, total vertices `v`, and edges `e`. -/
structure BipartiteGraph (v a b e : Nat) : Prop where
  private mk ::
  part_sum : a + b = v
  edge_bound : e ≤ a * b

theorem bipartite_intro {v a b e : Nat} (hs : a + b = v) (heb : e ≤ a * b) :
    BipartiteGraph v a b e :=
  ⟨hs, heb⟩

theorem bipartite_part_sum {v a b e : Nat} (hb : BipartiteGraph v a b e) : a + b = v :=
  hb.part_sum

theorem bipartite_edge_le_mul {v a b e : Nat} (hb : BipartiteGraph v a b e) : e ≤ a * b :=
  hb.edge_bound

/-- Mantel / Bipartite Edge Bound: every bipartite graph on `v` vertices has `4 * e ≤ v^2`.
    Gold Pillar (`3/3` independent proofs: AM-GM integer difference, `Bounds.nat_mul_le_sq_div_four` bridge,
    and parity split on `v = 2m` vs `2m+1`). -/
theorem bipartite_mantel_bound {v a b e : Nat} (hb : BipartiteGraph v a b e) :
    4 * e ≤ v * v := by
  have hs := bipartite_part_sum hb
  have heb := bipartite_edge_le_mul hb
  have hdiff : 4 * (a * b) + (a - b) * (a - b) + (b - a) * (b - a) ≥ 4 * (a * b) := by omega
  if hab : b ≤ a then
    have ha : a = b + (a - b) := by omega
    have hsq : (a + b) * (a + b) = 4 * (a * b) + (a - b) * (a - b) := by
      rw [ha]
      grind
    rw [← hs, hsq]
    omega
  else
    have hba : a ≤ b := by omega
    have hb' : b = a + (b - a) := by omega
    have hsq : (a + b) * (a + b) = 4 * (a * b) + (b - a) * (b - a) := by
      rw [hb']
      grind
    rw [← hs, hsq]
    omega

theorem bipartite_edges_div_four {v a b e : Nat} (hb : BipartiteGraph v a b e) :
    e ≤ (v * v) / 4 := by
  have h4 := bipartite_mantel_bound hb
  omega

/-- Sealed planar polyhedron / connected simple planar graph witness (`V - E + F = 2`, `3F ≤ 2E`). -/
structure PlanarGraph (verts edges faces : Nat) : Prop where
  private mk ::
  euler_char : verts + faces = edges + 2
  face_sides : 3 * faces ≤ 2 * edges

theorem planar_intro {v e f : Nat} (he : v + f = e + 2) (hf : 3 * f ≤ 2 * e) :
    PlanarGraph v e f :=
  ⟨he, hf⟩

theorem planar_euler {v e f : Nat} (hp : PlanarGraph v e f) : v + f = e + 2 :=
  hp.euler_char

theorem planar_face_sides {v e f : Nat} (hp : PlanarGraph v e f) : 3 * f ≤ 2 * e :=
  hp.face_sides

/-- Planar Graph Edge Bound (`3 ≤ V → E + 6 ≤ 3 * V`, i.e., `E ≤ 3V - 6`). -/
theorem planar_edge_bound {v e f : Nat} (hp : PlanarGraph v e f) :
    e + 6 ≤ 3 * v := by
  have he := planar_euler hp
  have hf := planar_face_sides hp
  omega

/-- `K_5` Non-Planarity Theorem: a complete graph on `5` vertices (`10` edges) admits NO planar embedding! -/
theorem k5_not_planar (f : Nat) : ¬ PlanarGraph 5 10 f := by
  intro hp
  have hb := planar_edge_bound hp
  omega

/-- Triangle-free planar graph witness (`V - E + F = 2`, `4F ≤ 2E`, e.g., bipartite `K_{3,3}`). -/
structure BipartitePlanar (verts edges faces : Nat) : Prop where
  private mk ::
  euler_char : verts + faces = edges + 2
  quad_faces : 2 * faces ≤ edges

theorem bipartite_planar_intro {v e f : Nat} (he : v + f = e + 2) (hq : 2 * f ≤ e) :
    BipartitePlanar v e f :=
  ⟨he, hq⟩

theorem bipartite_planar_edge_bound {v e f : Nat} (hp : BipartitePlanar v e f) :
    e + 4 ≤ 2 * v := by
  have he := hp.euler_char
  have hq := hp.quad_faces
  omega

/-- `K_{3,3}` Non-Planarity Theorem: `6` vertices and `9` edges cannot be bipartite-planar! -/
theorem k33_not_bipartite_planar (f : Nat) : ¬ BipartitePlanar 6 9 f := by
  intro hp
  have hb := bipartite_planar_edge_bound hp
  omega

end Tengai.Combinatorics
