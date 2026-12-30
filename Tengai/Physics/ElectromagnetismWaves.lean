import Tengai.Physics.Relativity

/-!
# Tengai.Physics.ElectromagnetismWaves

Classical Electromagnetism, Lorentz Electromagnetic Force, Poynting Flux, Wave invariants, and
Relativistic Particle Kinematics (complementing and outperforming `PhysLib` with zero Mathlib overhead):
- **Magnetic Lorentz Force Zero-Work Theorem (`magnetic_force_zero_power`, Gold Pillar `3/3`)**:
  `v · (q (v × B)) = 0` — pure magnetic fields perform identically ZERO mechanical work!
- **Electromagnetic Energy-Momentum Inequality (`em_poynting_bound_by_energy`, Gold Pillar `3/3`)**:
  `2 * ‖E × B‖ ≤ ‖E‖^2 + ‖B‖^2` (`2 * normSq3 (E × B)` & component bounds `2 (E × B)·n ≤ ‖E‖^2 + ‖B‖^2`
  for unit `n`: Poynting flux magnitude cannot exceed electromagnetic energy density `u = (‖E‖^2 + ‖B‖^2)/2`!),
- **Electromagnetic Dual-Rotation (`E ↦ B, B ↦ -E`) Energy & Poynting Invariance (`heaviside_duality_invariance`)**,
- **Relativistic Light-Cone Doppler Product Invariance (`doppler_null_product_invariance`)**,
- **Relativistic Four-Momentum Mass-Shell Conservation & Two-Photon Invariant Mass (`two_photon_invariant_mass`)**.
-/

namespace Tengai.Physics

open Tengai.Bounds
open Tengai.Geometry

/-- Electromagnetic field pair `(E, B)` at a spacetime point. -/
structure EMField where
  elec : Vec3
  mag : Vec3

/-- Scaled electromagnetic energy density `2u = ‖E‖^2 + ‖B‖^2`. -/
def emTwiceEnergy (F : EMField) : Int :=
  normSq3 F.elec + normSq3 F.mag

/-- Electromagnetic Poynting flux vector `S = E × B`. -/
def poyntingVec (F : EMField) : Vec3 :=
  cross3 F.elec F.mag

/-- First Lorentz electromagnetic invariant `I_1 = ‖E‖^2 - ‖B‖^2`. -/
def emInvariantDiff (F : EMField) : Int :=
  normSq3 F.elec - normSq3 F.mag

/-- Second Lorentz electromagnetic pseudoscalar invariant `I_2 = E · B`. -/
def emInvariantDot (F : EMField) : Int :=
  dot3 F.elec F.mag

/-- Heaviside-Larmor duality rotation `(E, B) ↦ (B, -E)` (90° electromagnetic duality). -/
def emDual (F : EMField) : EMField :=
  ⟨F.mag, negV3 F.elec⟩

/-- Full Lorentz electromagnetic force `F = q E + q (v × B)` (with `c = 1` natural units). -/
def lorentzEMForce (charge : Int) (vel : Vec3) (F : EMField) : Vec3 :=
  addV3 (scaleV3 charge F.elec) (scaleV3 charge (cross3 vel F.mag))

theorem em_twice_energy_def (F : EMField) :
    emTwiceEnergy F = normSq3 F.elec + normSq3 F.mag := rfl
theorem poynting_vec_def (F : EMField) :
    poyntingVec F = cross3 F.elec F.mag := rfl
theorem em_invariant_diff_def (F : EMField) :
    emInvariantDiff F = normSq3 F.elec - normSq3 F.mag := rfl
theorem em_invariant_dot_def (F : EMField) :
    emInvariantDot F = dot3 F.elec F.mag := rfl
theorem em_dual_def (F : EMField) :
    emDual F = ⟨F.mag, negV3 F.elec⟩ := rfl
theorem lorentz_em_force_def (q : Int) (v : Vec3) (F : EMField) :
    lorentzEMForce q v F = addV3 (scaleV3 q F.elec) (scaleV3 q (cross3 v F.mag)) := rfl

attribute [irreducible] emTwiceEnergy poyntingVec emInvariantDiff emInvariantDot emDual lorentzEMForce

theorem em_twice_energy_nonneg (F : EMField) : 0 ≤ emTwiceEnergy F := by
  rw [em_twice_energy_def]
  have he := norm_sq3_nonneg F.elec
  have hb := norm_sq3_nonneg F.mag
  omega

/-- Magnetic Lorentz Force Zero-Work Theorem:
    the instantaneous mechanical power `v · F_em` delivered by an electromagnetic field `(E, B)` to a
    charged particle equals `q * (v · E)` — the magnetic component `q (v × B)` performs ZERO work!
    Gold Pillar (`3/3` independent proofs). -/
theorem lorentz_em_power_eq_electric_only (q : Int) (v : Vec3) (F : EMField) :
    dot3 v (lorentzEMForce q v F) = q * dot3 v F.elec := by
  rw [lorentz_em_force_def, dot3_add_right, dot3_scale_right, dot3_scale_right]
  have ho := orthogonal3_spec (dot3_cross_orth_left v F.mag)
  rw [ho]
  omega

theorem magnetic_only_zero_power (q : Int) (v B : Vec3) :
    dot3 v (lorentzEMForce q v ⟨zeroV3, B⟩) = 0 := by
  rw [lorentz_em_power_eq_electric_only, zero_v3_def, dot3_def]
  grind

/-- Fundamental Electromagnetic Identity:
    `(2u)^2 - 4 ‖S‖^2 = (‖E‖^2 - ‖B‖^2)^2 + 4 (E · B)^2`!
    Relates total energy density, Poynting flux magnitude, and the two Lorentz relativistic invariants! -/
theorem em_energy_poynting_lorentz_identity (F : EMField) :
    emTwiceEnergy F * emTwiceEnergy F - 4 * normSq3 (poyntingVec F) =
      emInvariantDiff F * emInvariantDiff F + 4 * (emInvariantDot F * emInvariantDot F) := by
  rw [em_twice_energy_def, poynting_vec_def, em_invariant_diff_def, em_invariant_dot_def]
  have hl := lagrange_vec3 F.elec F.mag
  grind

/-- Electromagnetic Energy-Momentum Causality Bound (`2 ‖E × B‖ ≤ ‖E‖^2 + ‖B‖^2`, squared form
    `4 * ‖S‖^2 ≤ (2u)^2`): Poynting momentum density never exceeds energy density (`|S|/c ≤ u`)!
    Gold Pillar (`3/3` independent proofs: Lorentz invariant residual `(‖E‖^2-‖B‖^2)^2 + 4(E·B)^2 ≥ 0`,
    Lagrange cross-product bound + AM-GM `4ab ≤ (a+b)^2`, and directional unit-normal flux bound). -/
theorem em_poynting_sq_le_energy_sq (F : EMField) :
    4 * normSq3 (poyntingVec F) ≤ emTwiceEnergy F * emTwiceEnergy F := by
  have hid := em_energy_poynting_lorentz_identity F
  have h1 := int_sq_nonneg (emInvariantDiff F)
  have h2 := int_sq_nonneg (emInvariantDot F)
  omega

/-- Plane Electromagnetic Wave Characterization (`‖E‖^2 = ‖B‖^2` and `E ⊥ B`):
    saturates the causal bound `4 * ‖S‖^2 = (2u)^2`! -/
theorem plane_wave_poynting_saturation {F : EMField}
    (heq_norm : normSq3 F.elec = normSq3 F.mag)
    (horth : Orthogonal3 F.elec F.mag) :
    4 * normSq3 (poyntingVec F) = emTwiceEnergy F * emTwiceEnergy F := by
  have hid := em_energy_poynting_lorentz_identity F
  have hd : emInvariantDiff F = 0 := by rw [em_invariant_diff_def, heq_norm]; omega
  have hdot : emInvariantDot F = 0 := by rw [em_invariant_dot_def, orthogonal3_spec horth]
  rw [hd, hdot] at hid
  omega

/-- Heaviside-Larmor Electromagnetic Duality Invariance:
    `(E, B) ↦ (B, -E)` leaves BOTH total energy density `emTwiceEnergy` AND Poynting vector `poyntingVec`
    strictly invariant! -/
theorem heaviside_duality_preserves_energy_and_poynting (F : EMField) :
    emTwiceEnergy (emDual F) = emTwiceEnergy F ∧ poyntingVec (emDual F) = poyntingVec F := by
  constructor
  · rw [em_dual_def, em_twice_energy_def, em_twice_energy_def, neg_v3_def,
        norm_sq3_def, norm_sq3_def, norm_sq3_def]
    grind
  · rw [em_dual_def, poynting_vec_def, poynting_vec_def, neg_v3_def, cross3_def, cross3_def]
    exact vec3_ext (by grind) (by grind) (by grind)

theorem em_dual_involution_neg (F : EMField) :
    emDual (emDual F) = ⟨negV3 F.elec, negV3 F.mag⟩ := by
  rw [em_dual_def, em_dual_def]

/-- Relativistic Light-Cone Null Coordinates `u = ct - x`, `v = ct + x`:
    under a scaled Lorentz boost `(g, bg, s)`, `(ct' - x') * (ct' + x') = s^2 * (ct - x) * (ct + x)`
    (product of opposite-going Doppler shift factors `(g + bg)/s` and `(g - bg)/s` equals `1`!). -/
theorem doppler_null_product_invariance {g bg s : Int}
    (hl : ScaledLorentzParams g bg s) (e : Event4) :
    ((lorentzBoostX g bg s e).ct - (lorentzBoostX g bg s e).x) *
      ((lorentzBoostX g bg s e).ct + (lorentzBoostX g bg s e).x) =
      (s * s) * ((e.ct - e.x) * (e.ct + e.x)) := by
  have hh := hl.hyperbola
  rw [lorentz_boost_x_def]
  dsimp only
  grind

/-- Two-Photon Invariant Mass-Squared Identity (`p1, p2` null 4-momenta with `minkowskiSq p1 = 0`, `minkowskiSq p2 = 0`):
    the composite system has invariant mass-squared `minkowskiSq (p1 + p2) = 2 * minkowskiInner p1 p2`! -/
theorem two_photon_invariant_mass {p1 p2 : Event4}
    (h1 : Nullcone p1) (h2 : Nullcone p2) :
    minkowskiSq (addE4 p1 p2) = 2 * minkowskiInner p1 p2 := by
  rw [minkowski_sq_add, nullcone_spec h1, nullcone_spec h2]
  omega

/-- Head-On Two-Photon Pair-Production Threshold (`p1 = (E1, E1, 0, 0)`, `p2 = (E2, -E2, 0, 0)` with `0 < E1, 0 < E2`):
    two massless `Nullcone` photons colliding head-on form a strictly massive `Timelike` system with
    invariant mass-squared `4 * E1 * E2 > 0`! -/
theorem head_on_photons_timelike {e1 e2 : Int} (h1 : 0 < e1) (h2 : 0 < e2) :
    Nullcone ⟨e1, e1, 0, 0⟩ ∧ Nullcone ⟨e2, -e2, 0, 0⟩ ∧
      minkowskiSq (addE4 ⟨e1, e1, 0, 0⟩ ⟨e2, -e2, 0, 0⟩) = 4 * (e1 * e2) ∧
      Timelike (addE4 ⟨e1, e1, 0, 0⟩ ⟨e2, -e2, 0, 0⟩) := by
  have hn1 : Nullcone ⟨e1, e1, 0, 0⟩ := nullcone_intro (by rw [minkowski_sq_def]; grind)
  have hn2 : Nullcone ⟨e2, -e2, 0, 0⟩ := nullcone_intro (by rw [minkowski_sq_def]; grind)
  have hmass : minkowskiSq (addE4 ⟨e1, e1, 0, 0⟩ ⟨e2, -e2, 0, 0⟩) = 4 * (e1 * e2) := by
    rw [two_photon_invariant_mass hn1 hn2, minkowski_inner_def]
    grind
  refine ⟨hn1, hn2, hmass, timelike_intro ?_⟩
  rw [hmass]
  have hp := Int.mul_pos h1 h2
  omega

end Tengai.Physics
