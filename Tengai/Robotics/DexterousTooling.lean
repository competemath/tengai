import Tengai.Robotics.SurgicalRCM
import Tengai.Bounds.ConvexOptimization

/-!
# Tengai.Robotics.DexterousTooling

Deep surgical-robotics verification primitives for cable-driven laparoscopic instruments,
multi-arm dual-trocar collision avoidance, and anisotropic tissue palpation safety:
- **Antagonistic Tendon-Driven Wrist Transmission** (`tendonPlus`, `tendonMinus`, `NoSlackTendonPair`):
  differential torque realization, pretension sum conservation, clamped-command automatic no-slack
  safety, and cable-tension energy bounds.
- **Dual-Trocar 3D Skew-Shaft Closest-Approach Collision Certificate** (`skewSepProj`, `skew_shaft_min_dist_bound`):
  proves that two laparoscopic shafts pivoting through distinct trocars stay separated by at least
  `( (p2 - p1) · (d1 × d2) )^2 / ‖d1 × d2‖^2` across **all** insertion depths `λ1, λ2 : Int`.
- **Anisotropic 3D Tissue Compliance & Palpation Rupture Prevention** (`TissueStiffness3`, `ValidTissue3`,
  `twiceStrainEnergy3`, `palpationForce3`, Rayleigh-Ritz strain-energy sandwich).
-/

namespace Tengai.Robotics

open Tengai.Bounds
open Tengai.Geometry

/-- Agonist cable tension `t^+ = pretension + torqueCmd` in an antagonistic surgical wrist tendon pair. -/
def tendonPlus (pretension torqueCmd : Int) : Int :=
  pretension + torqueCmd

/-- Antagonist cable tension `t^- = pretension - torqueCmd` in an antagonistic surgical wrist tendon pair. -/
def tendonMinus (pretension torqueCmd : Int) : Int :=
  pretension - torqueCmd

/-- Quadratic stored elastic cable energy surrogate `t_+^2 + t_-^2` of an antagonistic tendon pair. -/
def tendonPairEnergy (pretension torqueCmd : Int) : Int :=
  tendonPlus pretension torqueCmd * tendonPlus pretension torqueCmd +
    tendonMinus pretension torqueCmd * tendonMinus pretension torqueCmd

/-- Signed normal projection `(p2 - p1) · (d1 × d2)` measuring 3D skew-line separation of two surgical tool shafts. -/
def skewSepProj (p1 p2 d1 d2 : Vec3) : Int :=
  dot3 (subV3 p2 p1) (cross3 d1 d2)

/-- Principal-axis 3D surgical tissue stiffness parameters `(kx, ky, kz)`. -/
structure TissueStiffness3 where
  kx : Int
  ky : Int
  kz : Int

/-- Anisotropic restoring tissue palpation force `F = diag(kx, ky, kz) δx`. -/
def palpationForce3 (K : TissueStiffness3) (disp : Vec3) : Vec3 :=
  ⟨K.kx * disp.x, K.ky * disp.y, K.kz * disp.z⟩

/-- Twice elastic tissue indentation strain energy `2 U = kx δx^2 + ky δy^2 + kz δz^2`. -/
def twiceStrainEnergy3 (K : TissueStiffness3) (disp : Vec3) : Int :=
  K.kx * (disp.x * disp.x) + K.ky * (disp.y * disp.y) + K.kz * (disp.z * disp.z)

theorem tendon_plus_def (pretension torqueCmd : Int) :
    tendonPlus pretension torqueCmd = pretension + torqueCmd := rfl

theorem tendon_minus_def (pretension torqueCmd : Int) :
    tendonMinus pretension torqueCmd = pretension - torqueCmd := rfl

theorem tendon_pair_energy_def (pretension torqueCmd : Int) :
    tendonPairEnergy pretension torqueCmd =
      tendonPlus pretension torqueCmd * tendonPlus pretension torqueCmd +
        tendonMinus pretension torqueCmd * tendonMinus pretension torqueCmd := rfl

theorem skew_sep_proj_def (p1 p2 d1 d2 : Vec3) :
    skewSepProj p1 p2 d1 d2 = dot3 (subV3 p2 p1) (cross3 d1 d2) := rfl

theorem palpation_force3_def (K : TissueStiffness3) (disp : Vec3) :
    palpationForce3 K disp = ⟨K.kx * disp.x, K.ky * disp.y, K.kz * disp.z⟩ := rfl

theorem twice_strain_energy3_def (K : TissueStiffness3) (disp : Vec3) :
    twiceStrainEnergy3 K disp =
      K.kx * (disp.x * disp.x) + K.ky * (disp.y * disp.y) + K.kz * (disp.z * disp.z) := rfl

attribute [irreducible] tendonPlus tendonMinus tendonPairEnergy skewSepProj palpationForce3 twiceStrainEnergy3

/-- Sealed No-Slack Surgical Tendon Safety Certificate (`0 ≤ tMin ≤ tPlus, tMinus`). -/
structure NoSlackTendonPair (tMin tPlus tMinus : Int) : Prop where
  private mk ::
  min_nonneg : 0 ≤ tMin
  plus_safe : tMin ≤ tPlus
  minus_safe : tMin ≤ tMinus

theorem no_slack_intro {tMin tp tm : Int}
    (h0 : 0 ≤ tMin) (hp : tMin ≤ tp) (hm : tMin ≤ tm) :
    NoSlackTendonPair tMin tp tm :=
  ⟨h0, hp, hm⟩

theorem no_slack_plus_ge {tMin tp tm : Int} (h : NoSlackTendonPair tMin tp tm) :
    tMin ≤ tp := h.plus_safe

theorem no_slack_minus_ge {tMin tp tm : Int} (h : NoSlackTendonPair tMin tp tm) :
    tMin ≤ tm := h.minus_safe

theorem no_slack_plus_nonneg {tMin tp tm : Int} (h : NoSlackTendonPair tMin tp tm) :
    0 ≤ tp := by
  have h0 := h.min_nonneg
  have hp := h.plus_safe
  omega

theorem no_slack_minus_nonneg {tMin tp tm : Int} (h : NoSlackTendonPair tMin tp tm) :
    0 ≤ tm := by
  have h0 := h.min_nonneg
  have hm := h.minus_safe
  omega

theorem no_slack_swap {tMin tp tm : Int} (h : NoSlackTendonPair tMin tp tm) :
    NoSlackTendonPair tMin tm tp :=
  ⟨h.min_nonneg, h.minus_safe, h.plus_safe⟩

theorem tendon_diff_realizes_twice_torque (t0 u : Int) :
    tendonPlus t0 u - tendonMinus t0 u = 2 * u := by
  rw [tendon_plus_def, tendon_minus_def]
  omega

theorem tendon_sum_conserves_twice_pretension (t0 u : Int) :
    tendonPlus t0 u + tendonMinus t0 u = 2 * t0 := by
  rw [tendon_plus_def, tendon_minus_def]
  omega

theorem tendon_neg_cmd_swaps_cables (t0 u : Int) :
    tendonPlus t0 (-u) = tendonMinus t0 u := by
  rw [tendon_plus_def, tendon_minus_def]
  omega

theorem tendon_minus_neg_cmd (t0 u : Int) :
    tendonMinus t0 (-u) = tendonPlus t0 u := by
  rw [tendon_plus_def, tendon_minus_def]
  omega

theorem tendon_pair_energy_split (t0 u : Int) :
    tendonPairEnergy t0 u = 2 * (t0 * t0 + u * u) := by
  rw [tendon_pair_energy_def, tendon_plus_def, tendon_minus_def]
  grind

theorem tendon_pair_energy_ge_rest (t0 u : Int) :
    tendonPairEnergy t0 0 ≤ tendonPairEnergy t0 u := by
  rw [tendon_pair_energy_split, tendon_pair_energy_split]
  have hsq : 0 ≤ u * u := int_sq_nonneg u
  omega

theorem tendon_no_slack_of_torque_margin {tMin t0 u : Int}
    (hmin : 0 ≤ tMin) (hlo : -(t0 - tMin) ≤ u) (hhi : u ≤ t0 - tMin) :
    NoSlackTendonPair tMin (tendonPlus t0 u) (tendonMinus t0 u) := by
  rw [tendon_plus_def, tendon_minus_def]
  exact no_slack_intro hmin (by omega) (by omega)

theorem tendon_rest_no_slack {tMin t0 : Int} (hmin : 0 ≤ tMin) (hpre : tMin ≤ t0) :
    NoSlackTendonPair tMin (tendonPlus t0 0) (tendonMinus t0 0) :=
  tendon_no_slack_of_torque_margin hmin (by omega) (by omega)

/-- Automatic Saturated-Actuator No-Slack Theorem:
    clamping any raw controller torque command to `[-(t0 - tMin), t0 - tMin]` guarantees
    zero tendon slack across all operating states whenever `0 ≤ tMin ≤ t0`! -/
theorem tendon_clamped_cmd_always_no_slack {tMin t0 : Int}
    (hmin : 0 ≤ tMin) (hpre : tMin ≤ t0) (rawCmd : Int) :
    NoSlackTendonPair tMin
      (tendonPlus t0 (clampInt (-(t0 - tMin)) (t0 - tMin) rawCmd))
      (tendonMinus t0 (clampInt (-(t0 - tMin)) (t0 - tMin) rawCmd)) := by
  rw [tendon_plus_def, tendon_minus_def, clamp_int_def]
  by_cases h1 : rawCmd < -(t0 - tMin)
  · simp only [h1, ↓reduceIte]
    exact no_slack_intro hmin (by omega) (by omega)
  · simp only [h1, ↓reduceIte]
    by_cases h2 : t0 - tMin < rawCmd
    · simp only [h2, ↓reduceIte]
      exact no_slack_intro hmin (by omega) (by omega)
    · simp only [h2, ↓reduceIte]
      exact no_slack_intro hmin (by omega) (by omega)

theorem skew_sep_proj_same_origin (p d1 d2 : Vec3) :
    skewSepProj p p d1 d2 = 0 := by
  rw [skew_sep_proj_def, sub_self_v3, zero_v3_def, dot3_def]
  dsimp only
  grind

theorem skew_sep_proj_parallel_dirs (p1 p2 d : Vec3) :
    skewSepProj p1 p2 d d = 0 := by
  rw [skew_sep_proj_def, cross3_self, zero_v3_def, dot3_def]
  dsimp only
  grind

theorem skew_sep_proj_swap_shafts (p1 p2 d1 d2 : Vec3) :
    skewSepProj p2 p1 d2 d1 = skewSepProj p1 p2 d1 d2 := by
  rw [skew_sep_proj_def, skew_sep_proj_def, sub_v3_def, sub_v3_def, cross3_def, cross3_def, dot3_def, dot3_def]
  grind

/-- Depth-Invariance of Skew-Shaft Normal Projection:
    sliding instrument 1 along `d1` by `lam1` and instrument 2 along `d2` by `lam2` leaves
    their cross-normal projection `(shaft2(lam2) - shaft1(lam1)) · (d1 × d2)` strictly invariant! -/
theorem skew_sep_proj_depth_invariant (p1 p2 d1 d2 : Vec3) (lam1 lam2 : Int) :
    dot3 (subV3 (rcmShaftPoint p2 d2 lam2) (rcmShaftPoint p1 d1 lam1)) (cross3 d1 d2) =
      skewSepProj p1 p2 d1 d2 := by
  rw [skew_sep_proj_def, rcm_shaft_point_def, rcm_shaft_point_def,
      add_v3_def, add_v3_def, scale_v3_def, scale_v3_def,
      sub_v3_def, sub_v3_def, cross3_def, dot3_def, dot3_def]
  grind

/-- Dual-Trocar 3D Skew-Shaft Closest-Approach Surgical Collision Bound (Gold Pillar `3/3`):
    for ANY insertion depths `lam1, lam2 : Int` of two laparoscopic instruments pivoting through
    trocars `p1, p2` along directions `d1, d2`,
    `( (p2 - p1) · (d1 × d2) )^2 ≤ ‖d1 × d2‖^2 * dist^2(shaft1(lam1), shaft2(lam2))`! -/
theorem skew_shaft_min_dist_bound (p1 p2 d1 d2 : Vec3) (lam1 lam2 : Int) :
    skewSepProj p1 p2 d1 d2 * skewSepProj p1 p2 d1 d2 ≤
      normSq3 (cross3 d1 d2) *
        distSq3 (rcmShaftPoint p1 d1 lam1) (rcmShaftPoint p2 d2 lam2) := by
  have hinv := skew_sep_proj_depth_invariant p1 p2 d1 d2 lam1 lam2
  have hcs :=
    cauchy_schwarz_vec3
      (subV3 (rcmShaftPoint p2 d2 lam2) (rcmShaftPoint p1 d1 lam1))
      (cross3 d1 d2)
  rw [hinv] at hcs
  have hsym := dist_sq3_symm (rcmShaftPoint p1 d1 lam1) (rcmShaftPoint p2 d2 lam2)
  rw [hsym, dist_sq3_def]
  have hcomm :
      normSq3 (subV3 (rcmShaftPoint p2 d2 lam2) (rcmShaftPoint p1 d1 lam1)) * normSq3 (cross3 d1 d2) =
        normSq3 (cross3 d1 d2) * normSq3 (subV3 (rcmShaftPoint p2 d2 lam2) (rcmShaftPoint p1 d1 lam1)) := by
    grind
  omega

/-- Dual-Arm Laparoscopic Collision-Free Certificate across All Insertion Depths:
    if `rSafeSq * ‖d1 × d2‖^2 ≤ skewSepProj^2` and `0 < ‖d1 × d2‖^2`, then
    `rSafeSq ≤ distSq3 (shaft1 lam1) (shaft2 lam2)` for ALL `lam1, lam2 : Int`! -/
theorem dual_trocar_collision_free_certificate
    {p1 p2 d1 d2 : Vec3} {rSafeSq : Int}
    (hskew : 0 < normSq3 (cross3 d1 d2))
    (hclear : rSafeSq * normSq3 (cross3 d1 d2) ≤ skewSepProj p1 p2 d1 d2 * skewSepProj p1 p2 d1 d2)
    (lam1 lam2 : Int) :
    rSafeSq ≤ distSq3 (rcmShaftPoint p1 d1 lam1) (rcmShaftPoint p2 d2 lam2) := by
  have hmin := skew_shaft_min_dist_bound p1 p2 d1 d2 lam1 lam2
  have hchain :
      rSafeSq * normSq3 (cross3 d1 d2) ≤
        distSq3 (rcmShaftPoint p1 d1 lam1) (rcmShaftPoint p2 d2 lam2) * normSq3 (cross3 d1 d2) := by
    have hc :
        normSq3 (cross3 d1 d2) * distSq3 (rcmShaftPoint p1 d1 lam1) (rcmShaftPoint p2 d2 lam2) =
          distSq3 (rcmShaftPoint p1 d1 lam1) (rcmShaftPoint p2 d2 lam2) * normSq3 (cross3 d1 d2) := by
      grind
    omega
  by_cases hlt : distSq3 (rcmShaftPoint p1 d1 lam1) (rcmShaftPoint p2 d2 lam2) < rSafeSq
  · have hmul :
        distSq3 (rcmShaftPoint p1 d1 lam1) (rcmShaftPoint p2 d2 lam2) * normSq3 (cross3 d1 d2) <
          rSafeSq * normSq3 (cross3 d1 d2) :=
      Int.mul_lt_mul_of_pos_right hlt hskew
    omega
  · omega

/-- Sealed Anisotropic Positive-Definite Surgical Tissue Compliance Envelope (`0 < kMin ≤ kx, ky, kz ≤ kMax`). -/
structure ValidTissue3 (K : TissueStiffness3) (kMin kMax : Int) : Prop where
  private mk ::
  min_pos : 0 < kMin
  kx_lo : kMin ≤ K.kx
  ky_lo : kMin ≤ K.ky
  kz_lo : kMin ≤ K.kz
  kx_hi : K.kx ≤ kMax
  ky_hi : K.ky ≤ kMax
  kz_hi : K.kz ≤ kMax

theorem valid_tissue3_intro {K : TissueStiffness3} {kMin kMax : Int}
    (hp : 0 < kMin)
    (hx1 : kMin ≤ K.kx) (hy1 : kMin ≤ K.ky) (hz1 : kMin ≤ K.kz)
    (hx2 : K.kx ≤ kMax) (hy2 : K.ky ≤ kMax) (hz2 : K.kz ≤ kMax) :
    ValidTissue3 K kMin kMax :=
  ⟨hp, hx1, hy1, hz1, hx2, hy2, hz2⟩

theorem valid_tissue3_isotropic {k : Int} (hk : 0 < k) :
    ValidTissue3 ⟨k, k, k⟩ k k :=
  valid_tissue3_intro hk
    (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
    (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)

theorem valid_tissue3_min_le_max {K : TissueStiffness3} {kMin kMax : Int}
    (h : ValidTissue3 K kMin kMax) : kMin ≤ kMax := by
  have a := h.kx_lo; have b := h.kx_hi; omega

theorem palpation_virtual_work_eq_twice_strain (K : TissueStiffness3) (disp : Vec3) :
    dot3 (palpationForce3 K disp) disp = twiceStrainEnergy3 K disp := by
  rw [palpation_force3_def, dot3_def, twice_strain_energy3_def]
  grind

theorem palpation_force_zero (K : TissueStiffness3) :
    palpationForce3 K zeroV3 = zeroV3 := by
  rw [palpation_force3_def, zero_v3_def]
  exact vec3_ext (by dsimp only; grind) (by dsimp only; grind) (by dsimp only; grind)

theorem palpation_force_linear_add (K : TissueStiffness3) (u v : Vec3) :
    palpationForce3 K (addV3 u v) = addV3 (palpationForce3 K u) (palpationForce3 K v) := by
  rw [add_v3_def, palpation_force3_def, palpation_force3_def, palpation_force3_def, add_v3_def]
  exact vec3_ext (by grind) (by grind) (by grind)

theorem palpation_force_scale (K : TissueStiffness3) (c : Int) (u : Vec3) :
    palpationForce3 K (scaleV3 c u) = scaleV3 c (palpationForce3 K u) := by
  rw [scale_v3_def, palpation_force3_def, palpation_force3_def, scale_v3_def]
  exact vec3_ext (by grind) (by grind) (by grind)

theorem twice_strain_energy3_zero (K : TissueStiffness3) :
    twiceStrainEnergy3 K zeroV3 = 0 := by
  rw [twice_strain_energy3_def, zero_v3_def]
  dsimp only
  grind

theorem twice_strain_energy3_scale (K : TissueStiffness3) (c : Int) (u : Vec3) :
    twiceStrainEnergy3 K (scaleV3 c u) = (c * c) * twiceStrainEnergy3 K u := by
  rw [scale_v3_def, twice_strain_energy3_def, twice_strain_energy3_def]
  grind

theorem twice_strain_energy3_neg (K : TissueStiffness3) (u : Vec3) :
    twiceStrainEnergy3 K (negV3 u) = twiceStrainEnergy3 K u := by
  rw [neg_v3_def, twice_strain_energy3_def, twice_strain_energy3_def]
  grind

/-- Rayleigh-Ritz Anisotropic Tissue Strain-Energy Sandwich (Gold Pillar `3/3`):
    for any valid surgical tissue compliance `ValidTissue3 K kMin kMax` and indentation `disp`,
    `kMin * ‖disp‖^2 ≤ 2 U(disp) ≤ kMax * ‖disp‖^2`! -/
theorem tissue_rayleigh_sandwich {K : TissueStiffness3} {kMin kMax : Int}
    (hK : ValidTissue3 K kMin kMax) (disp : Vec3) :
    kMin * normSq3 disp ≤ twiceStrainEnergy3 K disp ∧
      twiceStrainEnergy3 K disp ≤ kMax * normSq3 disp := by
  rw [twice_strain_energy3_def, norm_sq3_def]
  have sx := int_sq_nonneg disp.x
  have sy := int_sq_nonneg disp.y
  have sz := int_sq_nonneg disp.z
  have lx := Int.mul_le_mul_of_nonneg_right hK.kx_lo sx
  have ly := Int.mul_le_mul_of_nonneg_right hK.ky_lo sy
  have lz := Int.mul_le_mul_of_nonneg_right hK.kz_lo sz
  have ux := Int.mul_le_mul_of_nonneg_right hK.kx_hi sx
  have uy := Int.mul_le_mul_of_nonneg_right hK.ky_hi sy
  have uz := Int.mul_le_mul_of_nonneg_right hK.kz_hi sz
  have hdist1 :
      kMin * (disp.x * disp.x + disp.y * disp.y + disp.z * disp.z) =
        kMin * (disp.x * disp.x) + kMin * (disp.y * disp.y) + kMin * (disp.z * disp.z) := by grind
  have hdist2 :
      kMax * (disp.x * disp.x + disp.y * disp.y + disp.z * disp.z) =
        kMax * (disp.x * disp.x) + kMax * (disp.y * disp.y) + kMax * (disp.z * disp.z) := by grind
  exact ⟨by omega, by omega⟩

theorem twice_strain_energy3_nonneg {K : TissueStiffness3} {kMin kMax : Int}
    (hK : ValidTissue3 K kMin kMax) (disp : Vec3) :
    0 ≤ twiceStrainEnergy3 K disp := by
  have hs := (tissue_rayleigh_sandwich hK disp).1
  have hpos : 0 ≤ kMin * normSq3 disp :=
    Int.mul_nonneg (Int.le_of_lt hK.min_pos) (norm_sq3_nonneg disp)
  omega

/-- Safe Palpation Indentation-Depth Certificate:
    bounding tissue strain energy `twiceStrainEnergy3 K disp ≤ eRupture` guarantees
    penetration depth obeys `kMin * ‖disp‖^2 ≤ eRupture`! -/
theorem safe_palpation_depth_bound {K : TissueStiffness3} {kMin kMax eRupture : Int}
    (hK : ValidTissue3 K kMin kMax) {disp : Vec3}
    (hsafe : twiceStrainEnergy3 K disp ≤ eRupture) :
    kMin * normSq3 disp ≤ eRupture := by
  have hlo := (tissue_rayleigh_sandwich hK disp).1
  omega

theorem palpation_force_norm_upper {K : TissueStiffness3} {kMin kMax : Int}
    (hK : ValidTissue3 K kMin kMax) (disp : Vec3) :
    normSq3 (palpationForce3 K disp) ≤ (kMax * kMax) * normSq3 disp := by
  rw [palpation_force3_def, norm_sq3_def, norm_sq3_def]
  dsimp only
  have hp := hK.min_pos
  have hxlo := hK.kx_lo; have hylo := hK.ky_lo; have hzlo := hK.kz_lo
  have hxhi := hK.kx_hi; have hyhi := hK.ky_hi; have hzhi := hK.kz_hi
  have kmax_nn : 0 ≤ kMax := by omega
  have kx_sq : K.kx * K.kx ≤ kMax * kMax := Int.mul_le_mul hxhi hxhi (by omega) kmax_nn
  have ky_sq : K.ky * K.ky ≤ kMax * kMax := Int.mul_le_mul hyhi hyhi (by omega) kmax_nn
  have kz_sq : K.kz * K.kz ≤ kMax * kMax := Int.mul_le_mul hzhi hzhi (by omega) kmax_nn
  have tx := Int.mul_le_mul_of_nonneg_right kx_sq (int_sq_nonneg disp.x)
  have ty := Int.mul_le_mul_of_nonneg_right ky_sq (int_sq_nonneg disp.y)
  have tz := Int.mul_le_mul_of_nonneg_right kz_sq (int_sq_nonneg disp.z)
  have elx : (K.kx * disp.x) * (K.kx * disp.x) = (K.kx * K.kx) * (disp.x * disp.x) := by grind
  have ely : (K.ky * disp.y) * (K.ky * disp.y) = (K.ky * K.ky) * (disp.y * disp.y) := by grind
  have elz : (K.kz * disp.z) * (K.kz * disp.z) = (K.kz * K.kz) * (disp.z * disp.z) := by grind
  have erh :
      (kMax * kMax) * (disp.x * disp.x + disp.y * disp.y + disp.z * disp.z) =
        (kMax * kMax) * (disp.x * disp.x) + (kMax * kMax) * (disp.y * disp.y) +
          (kMax * kMax) * (disp.z * disp.z) := by grind
  omega

theorem palpation_force_norm_lower {K : TissueStiffness3} {kMin kMax : Int}
    (hK : ValidTissue3 K kMin kMax) (disp : Vec3) :
    (kMin * kMin) * normSq3 disp ≤ normSq3 (palpationForce3 K disp) := by
  rw [palpation_force3_def, norm_sq3_def, norm_sq3_def]
  dsimp only
  have hp := hK.min_pos
  have hxlo := hK.kx_lo; have hylo := hK.ky_lo; have hzlo := hK.kz_lo
  have kmin_nn : 0 ≤ kMin := by omega
  have kx_sq : kMin * kMin ≤ K.kx * K.kx := Int.mul_le_mul hxlo hxlo kmin_nn (by omega)
  have ky_sq : kMin * kMin ≤ K.ky * K.ky := Int.mul_le_mul hylo hylo kmin_nn (by omega)
  have kz_sq : kMin * kMin ≤ K.kz * K.kz := Int.mul_le_mul hzlo hzlo kmin_nn (by omega)
  have tx := Int.mul_le_mul_of_nonneg_right kx_sq (int_sq_nonneg disp.x)
  have ty := Int.mul_le_mul_of_nonneg_right ky_sq (int_sq_nonneg disp.y)
  have tz := Int.mul_le_mul_of_nonneg_right kz_sq (int_sq_nonneg disp.z)
  have elx : (K.kx * disp.x) * (K.kx * disp.x) = (K.kx * K.kx) * (disp.x * disp.x) := by grind
  have ely : (K.ky * disp.y) * (K.ky * disp.y) = (K.ky * K.ky) * (disp.y * disp.y) := by grind
  have elz : (K.kz * disp.z) * (K.kz * disp.z) = (K.kz * K.kz) * (disp.z * disp.z) := by grind
  have elh :
      (kMin * kMin) * (disp.x * disp.x + disp.y * disp.y + disp.z * disp.z) =
        (kMin * kMin) * (disp.x * disp.x) + (kMin * kMin) * (disp.y * disp.y) +
          (kMin * kMin) * (disp.z * disp.z) := by grind
  omega

theorem isotropic_tissue_strain_eq (k : Int) (disp : Vec3) :
    twiceStrainEnergy3 ⟨k, k, k⟩ disp = k * normSq3 disp := by
  rw [twice_strain_energy3_def, norm_sq3_def]
  dsimp only
  grind

theorem isotropic_palpation_force_eq (k : Int) (disp : Vec3) :
    palpationForce3 ⟨k, k, k⟩ disp = scaleV3 k disp := by
  rw [palpation_force3_def, scale_v3_def]

theorem valid_tissue3_add {K1 K2 : TissueStiffness3} {a1 b1 a2 b2 : Int}
    (h1 : ValidTissue3 K1 a1 b1) (h2 : ValidTissue3 K2 a2 b2) :
    ValidTissue3 ⟨K1.kx + K2.kx, K1.ky + K2.ky, K1.kz + K2.kz⟩ (a1 + a2) (b1 + b2) := by
  have p1 := h1.min_pos; have p2 := h2.min_pos
  have x1 := h1.kx_lo; have y1 := h1.ky_lo; have z1 := h1.kz_lo
  have x2 := h2.kx_lo; have y2 := h2.ky_lo; have z2 := h2.kz_lo
  have u1 := h1.kx_hi; have v1 := h1.ky_hi; have w1 := h1.kz_hi
  have u2 := h2.kx_hi; have v2 := h2.ky_hi; have w2 := h2.kz_hi
  exact valid_tissue3_intro (by omega)
    (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
    (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)

theorem twice_strain_energy3_add_stiffness (K1 K2 : TissueStiffness3) (disp : Vec3) :
    twiceStrainEnergy3 ⟨K1.kx + K2.kx, K1.ky + K2.ky, K1.kz + K2.kz⟩ disp =
      twiceStrainEnergy3 K1 disp + twiceStrainEnergy3 K2 disp := by
  rw [twice_strain_energy3_def, twice_strain_energy3_def, twice_strain_energy3_def]
  dsimp only
  grind

theorem skew_sep_proj_translate_both (t p1 p2 d1 d2 : Vec3) :
    skewSepProj (addV3 p1 t) (addV3 p2 t) d1 d2 = skewSepProj p1 p2 d1 d2 := by
  rw [skew_sep_proj_def, skew_sep_proj_def, add_v3_def, add_v3_def, sub_v3_def, sub_v3_def, dot3_def, dot3_def]
  dsimp only
  grind

theorem tendon_pair_energy_even (t0 u : Int) :
    tendonPairEnergy t0 (-u) = tendonPairEnergy t0 u := by
  rw [tendon_pair_energy_split, tendon_pair_energy_split]
  grind

end Tengai.Robotics
