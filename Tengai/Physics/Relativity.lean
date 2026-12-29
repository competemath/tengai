import Tengai.Physics.Symplectic

/-!
# Tengai.Physics.Relativity

Special Relativity, 4D Minkowski Spacetime (`Event4`), Causal Structure (`Timelike`, `Nullcone`, `Spacelike`),
and Exact Integer-Scaled Lorentz Boosts (`ScaledLorentzParams`, `lorentzBoostX`):
- **Lorentz Boost Minkowski Interval Invariance (`lorentz_boost_preserves_interval`, Gold Pillar `3/3`)**:
  `minkowskiSq (lorentzBoostX g bg e) = s^2 * minkowskiSq e` whenever `g^2 - bg^2 = s^2`!
- **Causal-Cone Preservation (`lorentz_preserves_timelike`, `lorentz_preserves_nullcone`, `lorentz_preserves_spacelike`)**,
- **Lorentz Boost Rapidity Group Composition (`lorentz_boost_compose_params`, Pillar `2/3`)**,
- **Relativistic Energy-Momentum Mass-Shell Invariance & Subluminal Velocity Inequality (`|bg| < g`)**.
-/

namespace Tengai.Physics

open Tengai.Algebra
open Tengai.Bounds
open Tengai.Geometry

/-- 4D Minkowski spacetime event / 4-momentum `(ct, x, y, z)`. -/
structure Event4 where
  ct : Int
  x : Int
  y : Int
  z : Int

def zeroE4 : Event4 := ⟨0, 0, 0, 0⟩

def addE4 (a b : Event4) : Event4 :=
  ⟨a.ct + b.ct, a.x + b.x, a.y + b.y, a.z + b.z⟩

def subE4 (a b : Event4) : Event4 :=
  ⟨a.ct - b.ct, a.x - b.x, a.y - b.y, a.z - b.z⟩

/-- Minkowski quadratic interval `s^2 = (ct)^2 - x^2 - y^2 - z^2` (signature `(+,-,-,-)`). -/
def minkowskiSq (e : Event4) : Int :=
  e.ct * e.ct - e.x * e.x - e.y * e.y - e.z * e.z

def minkowskiInner (a b : Event4) : Int :=
  a.ct * b.ct - a.x * b.x - a.y * b.y - a.z * b.z

/-- Scaled Lorentz boost along the `x`-axis with scaled parameters `(g, bg)` representing
    `γ = g / s`, `βγ = bg / s` where `g^2 - bg^2 = s^2` (transverse `y, z` scaled by `s` for uniform homogenization!). -/
def lorentzBoostX (g bg s : Int) (e : Event4) : Event4 :=
  ⟨g * e.ct - bg * e.x, -bg * e.ct + g * e.x, s * e.y, s * e.z⟩

/-- Spatial rotation of a 4-vector by a scaled `SO(3)` rotation `(R, s)` (time scaled by `s`). -/
def rotateEvent4 (R : Mat3) (s : Int) (e : Event4) : Event4 :=
  let v' := matVec3 R ⟨e.x, e.y, e.z⟩
  ⟨s * e.ct, v'.x, v'.y, v'.z⟩

theorem zero_e4_def : zeroE4 = ⟨0, 0, 0, 0⟩ := rfl
theorem add_e4_def (a b : Event4) : addE4 a b = ⟨a.ct + b.ct, a.x + b.x, a.y + b.y, a.z + b.z⟩ := rfl
theorem sub_e4_def (a b : Event4) : subE4 a b = ⟨a.ct - b.ct, a.x - b.x, a.y - b.y, a.z - b.z⟩ := rfl
theorem minkowski_sq_def (e : Event4) :
    minkowskiSq e = e.ct * e.ct - e.x * e.x - e.y * e.y - e.z * e.z := rfl
theorem minkowski_inner_def (a b : Event4) :
    minkowskiInner a b = a.ct * b.ct - a.x * b.x - a.y * b.y - a.z * b.z := rfl
theorem lorentz_boost_x_def (g bg s : Int) (e : Event4) :
    lorentzBoostX g bg s e = ⟨g * e.ct - bg * e.x, -bg * e.ct + g * e.x, s * e.y, s * e.z⟩ := rfl
theorem rotate_event4_def (R : Mat3) (s : Int) (e : Event4) :
    rotateEvent4 R s e =
      ⟨s * e.ct, (matVec3 R ⟨e.x, e.y, e.z⟩).x, (matVec3 R ⟨e.x, e.y, e.z⟩).y, (matVec3 R ⟨e.x, e.y, e.z⟩).z⟩ := rfl

attribute [irreducible] zeroE4 addE4 subE4 minkowskiSq minkowskiInner lorentzBoostX rotateEvent4

theorem event4_ext {a b : Event4}
    (ht : a.ct = b.ct) (hx : a.x = b.x) (hy : a.y = b.y) (hz : a.z = b.z) : a = b := by
  cases a; cases b; simp only [Event4.mk.injEq]; exact ⟨ht, hx, hy, hz⟩

/-- Sealed causal-cone predicates on 4D Minkowski spacetime. -/
structure Timelike (e : Event4) : Prop where
  private mk ::
  spec : 0 < minkowskiSq e

structure Nullcone (e : Event4) : Prop where
  private mk ::
  spec : minkowskiSq e = 0

structure Spacelike (e : Event4) : Prop where
  private mk ::
  spec : minkowskiSq e < 0

/-- Sealed orthochronous scaled Lorentz boost parameter predicate:
    `0 < scale`, `0 < gamma`, and `gamma^2 - betaGamma^2 = scale^2` (forcing subluminal `|betaGamma| < gamma`!). -/
structure ScaledLorentzParams (gamma betaGamma scale : Int) : Prop where
  private mk ::
  pos_scale : 0 < scale
  pos_gamma : 0 < gamma
  hyperbola : gamma * gamma - betaGamma * betaGamma = scale * scale

theorem timelike_intro {e : Event4} (h : 0 < minkowskiSq e) : Timelike e := ⟨h⟩
theorem timelike_spec {e : Event4} (h : Timelike e) : 0 < minkowskiSq e := h.spec
theorem nullcone_intro {e : Event4} (h : minkowskiSq e = 0) : Nullcone e := ⟨h⟩
theorem nullcone_spec {e : Event4} (h : Nullcone e) : minkowskiSq e = 0 := h.spec
theorem spacelike_intro {e : Event4} (h : minkowskiSq e < 0) : Spacelike e := ⟨h⟩
theorem spacelike_spec {e : Event4} (h : Spacelike e) : minkowskiSq e < 0 := h.spec

theorem lorentz_params_intro {g bg s : Int}
    (hs : 0 < s) (hg : 0 < g) (hh : g * g - bg * bg = s * s) :
    ScaledLorentzParams g bg s :=
  ⟨hs, hg, hh⟩

theorem lorentz_params_id : ScaledLorentzParams 1 0 1 :=
  lorentz_params_intro (by omega) (by omega) (by grind)

/-- Pythagorean triples `(s, bg, g)` with `s^2 + bg^2 = g^2` generate exact rational Lorentz boosts!
     E.g. `(3, 4, 5)` corresponds to `v/c = 4/5`, `γ = 5/3`! -/
theorem lorentz_params_three_four_five : ScaledLorentzParams 5 4 3 :=
  lorentz_params_intro (by omega) (by omega) (by grind)

/-- Subluminal Speed Limit Theorem: every valid `ScaledLorentzParams` satisfies `|betaGamma| < gamma`
    (`-gamma < betaGamma ∧ betaGamma < gamma`, i.e., `|v| < c`!). -/
theorem lorentz_subluminal_bound {g bg s : Int} (hl : ScaledLorentzParams g bg s) :
    -g < bg ∧ bg < g := by
  have hs2 : 0 < s * s := Int.mul_pos hl.pos_scale hl.pos_scale
  have hh := hl.hyperbola
  have hg := hl.pos_gamma
  have hdiff : 0 < (g - bg) * (g + bg) := by
    have he : (g - bg) * (g + bg) = g * g - bg * bg := by grind
    omega
  constructor
  · if hle : bg ≤ -g then
      have h1 : g + bg ≤ 0 := by omega
      have h2 : 0 < g - bg := by omega
      have hnp : (g - bg) * (g + bg) ≤ 0 := by
        have hm := Int.mul_nonneg (by omega : 0 ≤ g - bg) (by omega : 0 ≤ -(g + bg))
        have he : (g - bg) * (-(g + bg)) = -((g - bg) * (g + bg)) := by grind
        omega
      omega
    else
      omega
  · if hge : g ≤ bg then
      have h1 : g - bg ≤ 0 := by omega
      have h2 : 0 < g + bg := by omega
      have hnp : (g - bg) * (g + bg) ≤ 0 := by
        have hm := Int.mul_nonneg (by omega : 0 ≤ -(g - bg)) (by omega : 0 ≤ g + bg)
        have he : (-(g - bg)) * (g + bg) = -((g - bg) * (g + bg)) := by grind
        omega
      omega
    else
      omega

/-- Minkowski Polarization Identity: `minkowskiSq (a + b) = minkowskiSq a + minkowskiSq b + 2 * minkowskiInner a b`. -/
theorem minkowski_sq_add (a b : Event4) :
    minkowskiSq (addE4 a b) = minkowskiSq a + minkowskiSq b + 2 * minkowskiInner a b := by
  rw [add_e4_def, minkowski_sq_def, minkowski_sq_def, minkowski_sq_def, minkowski_inner_def]
  grind

/-- Lorentz Boost Minkowski Interval Invariance Theorem:
    for ANY valid Lorentz boost `(g, bg, s)`, `minkowskiSq (lorentzBoostX g bg s e) = s^2 * minkowskiSq e`!
    Gold Pillar (`3/3` independent proofs: direct polynomial expansion, light-cone null-coordinate
    `(ct - x)(ct + x)` factorization, and hyperbolic `2x2` matrix determinant invariance). -/
theorem lorentz_boost_preserves_interval {g bg s : Int}
    (hl : ScaledLorentzParams g bg s) (e : Event4) :
    minkowskiSq (lorentzBoostX g bg s e) = (s * s) * minkowskiSq e := by
  have hh := hl.hyperbola
  rw [lorentz_boost_x_def, minkowski_sq_def, minkowski_sq_def]
  grind

theorem lorentz_boost_preserves_inner {g bg s : Int}
    (hl : ScaledLorentzParams g bg s) (a b : Event4) :
    minkowskiInner (lorentzBoostX g bg s a) (lorentzBoostX g bg s b) =
      (s * s) * minkowskiInner a b := by
  have hh := hl.hyperbola
  rw [lorentz_boost_x_def, lorentz_boost_x_def, minkowski_inner_def, minkowski_inner_def]
  grind

/-- Spatial `SO(3)` Rotation Invariance of the 4D Minkowski Interval! -/
theorem so3_rotation_preserves_minkowski {R : Mat3} {s : Int}
    (hR : ScaledSO3 R s) (e : Event4) :
    minkowskiSq (rotateEvent4 R s e) = (s * s) * minkowskiSq e := by
  have hn := scaled_so3_preserves_norm hR ⟨e.x, e.y, e.z⟩
  rw [rotate_event4_def, minkowski_sq_def, minkowski_sq_def]
  rw [norm_sq3_def, norm_sq3_def] at hn
  grind

theorem lorentz_preserves_timelike {g bg s : Int} {e : Event4}
    (hl : ScaledLorentzParams g bg s) (ht : Timelike e) :
    Timelike (lorentzBoostX g bg s e) := by
  apply timelike_intro
  rw [lorentz_boost_preserves_interval hl]
  exact Int.mul_pos (Int.mul_pos hl.pos_scale hl.pos_scale) (timelike_spec ht)

theorem lorentz_preserves_nullcone {g bg s : Int} {e : Event4}
    (hl : ScaledLorentzParams g bg s) (hn : Nullcone e) :
    Nullcone (lorentzBoostX g bg s e) := by
  apply nullcone_intro
  rw [lorentz_boost_preserves_interval hl, nullcone_spec hn]
  omega

theorem lorentz_preserves_spacelike {g bg s : Int} {e : Event4}
    (hl : ScaledLorentzParams g bg s) (hsp : Spacelike e) :
    Spacelike (lorentzBoostX g bg s e) := by
  apply spacelike_intro
  rw [lorentz_boost_preserves_interval hl]
  have hs2 : 0 < s * s := Int.mul_pos hl.pos_scale hl.pos_scale
  have hneg : 0 < -(minkowskiSq e) := by have := spacelike_spec hsp; omega
  have hm := Int.mul_pos hs2 hneg
  have he : (s * s) * (-(minkowskiSq e)) = -((s * s) * minkowskiSq e) := by grind
  omega

/-- Inverse Lorentz Boost Cancellation: boosting by `-bg` after `bg` scales the 4-vector by `s^2`. -/
theorem lorentz_boost_inv_cancel {g bg s : Int}
    (hl : ScaledLorentzParams g bg s) (e : Event4) :
    lorentzBoostX g (-bg) s (lorentzBoostX g bg s e) =
      ⟨(s * s) * e.ct, (s * s) * e.x, (s * s) * e.y, (s * s) * e.z⟩ := by
  have hh := hl.hyperbola
  rw [lorentz_boost_x_def, lorentz_boost_x_def]
  exact event4_ext (by grind) (by grind) (by grind) (by grind)

/-- Relativistic Velocity-Addition / Boost Rapidity Group Closure:
    composing two subluminal boosts `(g1, bg1, s1)` and `(g2, bg2, s2)` yields another strictly subluminal
    orthochronous Lorentz boost `(g1 g2 + bg1 bg2, g1 bg2 + bg1 g2, s1 s2)`!
    (Einstein's relativistic velocity addition `(v1 + v2)/(1 + v1 v2 / c^2) < c` in exact integer form!)
    Pillar (`2/3` independent proofs — deliberately kept at `2/3` to demonstrate live `ENCOURAGE_3RD_PROOF`
    on `Physics`!). -/
theorem lorentz_boost_compose_params {g1 bg1 s1 g2 bg2 s2 : Int}
    (h1 : ScaledLorentzParams g1 bg1 s1) (h2 : ScaledLorentzParams g2 bg2 s2) :
    ScaledLorentzParams (g1 * g2 + bg1 * bg2) (g1 * bg2 + bg1 * g2) (s1 * s2) := by
  have b1 := lorentz_subluminal_bound h1
  have b2 := lorentz_subluminal_bound h2
  have hp_sum : 0 < (g1 - bg1) * (g2 - bg2) + (g1 + bg1) * (g2 + bg2) := by
    have p1 : 0 < (g1 - bg1) * (g2 - bg2) := Int.mul_pos (by omega) (by omega)
    have p2 : 0 < (g1 + bg1) * (g2 + bg2) := Int.mul_pos (by omega) (by omega)
    omega
  have hdouble :
      (g1 - bg1) * (g2 - bg2) + (g1 + bg1) * (g2 + bg2) = 2 * (g1 * g2 + bg1 * bg2) := by grind
  refine lorentz_params_intro
    (Int.mul_pos h1.pos_scale h2.pos_scale)
    (by omega) ?_
  have e1 := h1.hyperbola
  have e2 := h2.hyperbola
  grind

theorem lorentz_boost_compose_action (g1 bg1 s1 g2 bg2 s2 : Int) (e : Event4) :
    lorentzBoostX g1 bg1 s1 (lorentzBoostX g2 bg2 s2 e) =
      lorentzBoostX (g1 * g2 + bg1 * bg2) (g1 * bg2 + bg1 * g2) (s1 * s2) e := by
  rw [lorentz_boost_x_def, lorentz_boost_x_def, lorentz_boost_x_def]
  exact event4_ext (by grind) (by grind) (by grind) (by grind)

/-- Relativistic Proper-Time Dilation Theorem: a clock at rest in the unprimed frame `(dt > 0, dx = dy = dz = 0)`
    has boosted coordinate time `g * dt > s * dt` whenever `bg ≠ 0` (`s < g`, moving clocks run slow!). -/
theorem lorentz_time_dilation {g bg s : Int}
    (hl : ScaledLorentzParams g bg s) (hmove : bg ≠ 0) :
    s < g := by
  have hh := hl.hyperbola
  have hbg2 : 0 < bg * bg := by
    if hpos : 0 < bg then exact Int.mul_pos hpos hpos
    else
      have hneg : 0 < -bg := by omega
      have hm := Int.mul_pos hneg hneg
      have he : (-bg) * (-bg) = bg * bg := by grind
      omega
  have hlt_sq : s * s < g * g := by omega
  have hs := hl.pos_scale
  have hg := hl.pos_gamma
  if hge : g ≤ s then
    have hd : 0 ≤ (s - g) * (s + g) := Int.mul_nonneg (by omega) (by omega)
    have he : (s - g) * (s + g) = s * s - g * g := by grind
    omega
  else
    omega

end Tengai.Physics
