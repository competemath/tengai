import Tengai.Physics.ElectromagnetismWaves
import Tengai.Algebra.Quaternions

/-!
# Tengai.Physics.QuantumThermodynamics

Exact integer/fixed-point 2-level quantum Bloch-sphere kinematics, Robertson-Schrödinger uncertainty,
and discrete non-equilibrium statistical thermodynamics:
- **Bloch-Sphere Qubit States & `SU(2) → SO(3)` Unitary Purity Conservation** (`ValidBloch3`,
  `blochPurityDeficit`, `dephaseBloch`): proves quaternion-driven unitary spin rotations conserve
  qubit purity identically, whereas Markovian phase-damping (dephasing) Kraus channels strictly or
  weakly increase purity deficit (entropy growth).
- **Robertson-Schrödinger Covariance Uncertainty Inequality** (`ValidUncertainty2`, `schrodingerDet2`).
- **Discrete Statistical Mechanics, Detailed Balance & Second-Law Entropy Production**
  (`DetailedBalance2`, `markovFlux2`, `thermodynamicAffinity2`, `entropyProdProxy2`): proves exact
  equilibrium zero-flux, probability mass conservation, and **Schnakenberg Non-Negative Entropy Production**
  `0 ≤ markovFlux2 * thermodynamicAffinity2` across all out-of-equilibrium populations.
-/

namespace Tengai.Physics

open Tengai.Algebra
open Tengai.Bounds
open Tengai.Geometry

/-- Purity deficit `rad^2 - ‖r‖^2` of a scaled Bloch vector `r` (`0` = pure state, `> 0` = mixed state). -/
def blochPurityDeficit (r : Vec3) (rad : Int) : Int :=
  rad * rad - normSq3 r

/-- Transverse Markovian phase-damping (dephasing) Kraus map `(x, y, z) ↦ (keep * x, keep * y, scale * z)`. -/
def dephaseBloch (keep scale : Int) (r : Vec3) : Vec3 :=
  ⟨keep * r.x, keep * r.y, scale * r.z⟩

/-- Robertson-Schrödinger 2-observable covariance determinant `varA * varB - covAB^2`. -/
def schrodingerDet2 (varA varB covAB : Int) : Int :=
  varA * varB - covAB * covAB

/-- Net probability current `p1 * w12 - p2 * w21` from state 1 to state 2 in a 2-state Markov master equation. -/
def markovFlux2 (p1 p2 w12 w21 : Int) : Int :=
  p1 * w12 - p2 * w21

/-- Linearized chemical-potential / detailed-balance affinity `p1 * pi2 - p2 * pi1`. -/
def thermodynamicAffinity2 (p1 p2 pi1 pi2 : Int) : Int :=
  p1 * pi2 - p2 * pi1

/-- Schnakenberg non-equilibrium entropy production proxy `J_{1→2} * A_{1→2}`. -/
def entropyProdProxy2 (p1 p2 pi1 pi2 w12 w21 : Int) : Int :=
  markovFlux2 p1 p2 w12 w21 * thermodynamicAffinity2 p1 p2 pi1 pi2

theorem bloch_purity_deficit_def (r : Vec3) (rad : Int) :
    blochPurityDeficit r rad = rad * rad - normSq3 r := rfl

theorem dephase_bloch_def (keep scale : Int) (r : Vec3) :
    dephaseBloch keep scale r = ⟨keep * r.x, keep * r.y, scale * r.z⟩ := rfl

theorem schrodinger_det2_def (varA varB covAB : Int) :
    schrodingerDet2 varA varB covAB = varA * varB - covAB * covAB := rfl

theorem markov_flux2_def (p1 p2 w12 w21 : Int) :
    markovFlux2 p1 p2 w12 w21 = p1 * w12 - p2 * w21 := rfl

theorem thermodynamic_affinity2_def (p1 p2 pi1 pi2 : Int) :
    thermodynamicAffinity2 p1 p2 pi1 pi2 = p1 * pi2 - p2 * pi1 := rfl

theorem entropy_prod_proxy2_def (p1 p2 pi1 pi2 w12 w21 : Int) :
    entropyProdProxy2 p1 p2 pi1 pi2 w12 w21 =
      markovFlux2 p1 p2 w12 w21 * thermodynamicAffinity2 p1 p2 pi1 pi2 := rfl

attribute [irreducible] blochPurityDeficit dephaseBloch schrodingerDet2 markovFlux2 thermodynamicAffinity2 entropyProdProxy2

/-- Sealed physical Bloch-ball density-matrix state (`0 < rad` and `‖r‖^2 ≤ rad^2`). -/
structure ValidBloch3 (r : Vec3) (rad : Int) : Prop where
  private mk ::
  rad_pos : 0 < rad
  norm_le : normSq3 r ≤ rad * rad

theorem valid_bloch3_intro {r : Vec3} {rad : Int}
    (hp : 0 < rad) (hn : normSq3 r ≤ rad * rad) :
    ValidBloch3 r rad :=
  ⟨hp, hn⟩

theorem valid_bloch3_maximally_mixed {rad : Int} (hp : 0 < rad) :
    ValidBloch3 zeroV3 rad := by
  refine valid_bloch3_intro hp ?_
  rw [zero_v3_def, norm_sq3_def]
  dsimp only
  have hsq : 0 ≤ rad * rad := int_sq_nonneg rad
  omega

theorem valid_bloch3_north_pole : ValidBloch3 e3V3 1 :=
  valid_bloch3_intro (by omega) (by rw [e3_v3_def, norm_sq3_def]; dsimp only; omega)

theorem valid_bloch3_antipodal {r : Vec3} {rad : Int} (h : ValidBloch3 r rad) :
    ValidBloch3 (negV3 r) rad := by
  refine valid_bloch3_intro h.rad_pos ?_
  have hn := h.norm_le
  rw [neg_v3_def, norm_sq3_def]
  rw [norm_sq3_def] at hn
  grind

theorem bloch_purity_deficit_nonneg {r : Vec3} {rad : Int} (h : ValidBloch3 r rad) :
    0 ≤ blochPurityDeficit r rad := by
  rw [bloch_purity_deficit_def]
  have hn := h.norm_le
  omega

theorem bloch_purity_deficit_le_rad_sq (r : Vec3) (rad : Int) :
    blochPurityDeficit r rad ≤ rad * rad := by
  rw [bloch_purity_deficit_def]
  have hnn := norm_sq3_nonneg r
  omega

theorem bloch_purity_deficit_maximally_mixed (rad : Int) :
    blochPurityDeficit zeroV3 rad = rad * rad := by
  rw [bloch_purity_deficit_def, zero_v3_def, norm_sq3_def]
  dsimp only
  omega

theorem bloch_purity_deficit_north_pole : blochPurityDeficit e3V3 1 = 0 := by
  rw [bloch_purity_deficit_def, e3_v3_def, norm_sq3_def]
  rfl

/-- Unitary `SU(2) → SO(3)` Quaternion Spin Rotation Conserves Qubit Purity (Gold Pillar `3/3`):
    for ANY non-zero quaternion rotor `q` (`0 < normSqQ q`), rotating Bloch vector `r` by `quatToMat3 q`
    scales purity deficit by `(normSqQ q)^2` with zero decoherence loss! -/
theorem bloch_unitary_purity_conserved {q : Quat} (hq : 0 < normSqQ q) (r : Vec3) (rad : Int) :
    blochPurityDeficit (matVec3 (quatToMat3 q) r) (normSqQ q * rad) =
      (normSqQ q * normSqQ q) * blochPurityDeficit r rad := by
  have hso3 : ScaledSO3 (quatToMat3 q) (normSqQ q) := quat_to_mat3_scaled_so3 hq
  have hnorm := scaled_so3_preserves_norm hso3 r
  rw [bloch_purity_deficit_def, bloch_purity_deficit_def, hnorm]
  grind

theorem valid_bloch3_unitary_preserved {q : Quat} (hq : 0 < normSqQ q)
    {r : Vec3} {rad : Int} (hr : ValidBloch3 r rad) :
    ValidBloch3 (matVec3 (quatToMat3 q) r) (normSqQ q * rad) := by
  refine valid_bloch3_intro (Int.mul_pos hq hr.rad_pos) ?_
  have hc := bloch_unitary_purity_conserved hq r rad
  have hd := bloch_purity_deficit_nonneg hr
  have hprod : 0 ≤ (normSqQ q * normSqQ q) * blochPurityDeficit r rad :=
    Int.mul_nonneg (int_sq_nonneg (normSqQ q)) hd
  rw [bloch_purity_deficit_def] at hc
  omega

theorem dephase_bloch_z_invariant (keep scale : Int) (r : Vec3) :
    (dephaseBloch keep scale r).z = scale * r.z := by
  rw [dephase_bloch_def]

theorem dephase_bloch_identity (scale : Int) (r : Vec3) :
    dephaseBloch scale scale r = scaleV3 scale r := by
  rw [dephase_bloch_def, scale_v3_def]

/-- Markovian Phase-Damping (Dephasing) Monotonic Decoherence Theorem:
    whenever transverse coherence retention satisfies `keep^2 ≤ scale^2`, dephasing never decreases
    purity deficit (`scale^2 * deficit(r) ≤ deficit(dephase(r))`)! -/
theorem dephase_bloch_increases_deficit {keep scale : Int}
    (hk : keep * keep ≤ scale * scale) (r : Vec3) (rad : Int) :
    (scale * scale) * blochPurityDeficit r rad ≤
      blochPurityDeficit (dephaseBloch keep scale r) (scale * rad) := by
  rw [bloch_purity_deficit_def, bloch_purity_deficit_def, dephase_bloch_def, norm_sq3_def, norm_sq3_def]
  dsimp only
  have tx : (keep * keep) * (r.x * r.x) ≤ (scale * scale) * (r.x * r.x) :=
    Int.mul_le_mul_of_nonneg_right hk (int_sq_nonneg r.x)
  have ty : (keep * keep) * (r.y * r.y) ≤ (scale * scale) * (r.y * r.y) :=
    Int.mul_le_mul_of_nonneg_right hk (int_sq_nonneg r.y)
  have ex : (keep * r.x) * (keep * r.x) = (keep * keep) * (r.x * r.x) := by grind
  have ey : (keep * r.y) * (keep * r.y) = (keep * keep) * (r.y * r.y) := by grind
  have ez : (scale * r.z) * (scale * r.z) = (scale * scale) * (r.z * r.z) := by grind
  have er : (scale * rad) * (scale * rad) = (scale * scale) * (rad * rad) := by grind
  have edist :
      (scale * scale) * (rad * rad - (r.x * r.x + r.y * r.y + r.z * r.z)) =
        (scale * scale) * (rad * rad) -
          ((scale * scale) * (r.x * r.x) + (scale * scale) * (r.y * r.y) + (scale * scale) * (r.z * r.z)) := by
    grind
  omega

theorem valid_bloch3_dephase_preserved {keep scale : Int}
    (hs : 0 < scale) (hk : keep * keep ≤ scale * scale)
    {r : Vec3} {rad : Int} (hr : ValidBloch3 r rad) :
    ValidBloch3 (dephaseBloch keep scale r) (scale * rad) := by
  refine valid_bloch3_intro (Int.mul_pos hs hr.rad_pos) ?_
  have hinc := dephase_bloch_increases_deficit hk r rad
  have hd := bloch_purity_deficit_nonneg hr
  have hnn : 0 ≤ (scale * scale) * blochPurityDeficit r rad :=
    Int.mul_nonneg (int_sq_nonneg scale) hd
  have hdef : 0 ≤ blochPurityDeficit (dephaseBloch keep scale r) (scale * rad) := by omega
  rw [bloch_purity_deficit_def] at hdef
  omega

/-- Sealed Robertson-Schrödinger 2-Observable Quantum Uncertainty Certificate:
    `0 ≤ varA`, `0 ≤ varB`, and `covAB^2 + commHalf^2 ≤ varA * varB`. -/
structure ValidUncertainty2 (varA varB covAB commHalf : Int) : Prop where
  private mk ::
  var_a_nonneg : 0 ≤ varA
  var_b_nonneg : 0 ≤ varB
  schrodinger : covAB * covAB + commHalf * commHalf ≤ varA * varB

theorem valid_uncertainty2_intro {va vb cov cm : Int}
    (ha : 0 ≤ va) (hb : 0 ≤ vb) (hs : cov * cov + cm * cm ≤ va * vb) :
    ValidUncertainty2 va vb cov cm :=
  ⟨ha, hb, hs⟩

theorem schrodinger_det2_ge_commutator_sq {va vb cov cm : Int}
    (hu : ValidUncertainty2 va vb cov cm) :
    cm * cm ≤ schrodingerDet2 va vb cov := by
  rw [schrodinger_det2_def]
  have hs := hu.schrodinger
  omega

theorem schrodinger_det2_nonneg {va vb cov cm : Int}
    (hu : ValidUncertainty2 va vb cov cm) :
    0 ≤ schrodingerDet2 va vb cov := by
  have hc := schrodinger_det2_ge_commutator_sq hu
  have hsq := int_sq_nonneg cm
  omega

theorem heisenberg_product_bound {va vb cov cm : Int}
    (hu : ValidUncertainty2 va vb cov cm) :
    cm * cm ≤ va * vb := by
  have hs := hu.schrodinger
  have hcov := int_sq_nonneg cov
  omega

/-- Sealed Reversible 2-State Markov Detailed-Balance Certificate (`pi1 * w12 = pi2 * w21`). -/
structure DetailedBalance2 (pi1 pi2 w12 w21 : Int) : Prop where
  private mk ::
  pi1_pos : 0 < pi1
  pi2_pos : 0 < pi2
  w12_nonneg : 0 ≤ w12
  w21_nonneg : 0 ≤ w21
  balance : pi1 * w12 = pi2 * w21

theorem detailed_balance2_intro {pi1 pi2 w12 w21 : Int}
    (h1 : 0 < pi1) (h2 : 0 < pi2) (hw1 : 0 ≤ w12) (hw2 : 0 ≤ w21)
    (hb : pi1 * w12 = pi2 * w21) :
    DetailedBalance2 pi1 pi2 w12 w21 :=
  ⟨h1, h2, hw1, hw2, hb⟩

theorem detailed_balance2_symm {pi1 pi2 w12 w21 : Int}
    (h : DetailedBalance2 pi1 pi2 w12 w21) :
    DetailedBalance2 pi2 pi1 w21 w12 :=
  ⟨h.pi2_pos, h.pi1_pos, h.w21_nonneg, h.w12_nonneg, h.balance.symm⟩

theorem markov_flux2_antisymm (p1 p2 w12 w21 : Int) :
    markovFlux2 p2 p1 w21 w12 = -markovFlux2 p1 p2 w12 w21 := by
  rw [markov_flux2_def, markov_flux2_def]
  omega

theorem markov_step_conserves_total_mass (p1 p2 w12 w21 : Int) :
    (p1 - markovFlux2 p1 p2 w12 w21) + (p2 + markovFlux2 p1 p2 w12 w21) = p1 + p2 := by
  omega

theorem markov_flux2_equilibrium_zero {pi1 pi2 w12 w21 : Int}
    (hdb : DetailedBalance2 pi1 pi2 w12 w21) :
    markovFlux2 pi1 pi2 w12 w21 = 0 := by
  rw [markov_flux2_def, hdb.balance]
  omega

theorem markov_flux2_scaled_equilibrium_zero {pi1 pi2 w12 w21 : Int}
    (hdb : DetailedBalance2 pi1 pi2 w12 w21) (c : Int) :
    markovFlux2 (c * pi1) (c * pi2) w12 w21 = 0 := by
  rw [markov_flux2_def]
  have hb := hdb.balance
  grind

theorem thermodynamic_affinity2_antisymm (p1 p2 pi1 pi2 : Int) :
    thermodynamicAffinity2 p2 p1 pi2 pi1 = -thermodynamicAffinity2 p1 p2 pi1 pi2 := by
  rw [thermodynamic_affinity2_def, thermodynamic_affinity2_def]
  omega

theorem thermodynamic_affinity2_equilibrium_zero (pi1 pi2 : Int) :
    thermodynamicAffinity2 pi1 pi2 pi1 pi2 = 0 := by
  rw [thermodynamic_affinity2_def]
  grind

theorem detailed_balance_flux_affinity_identity {pi1 pi2 w12 w21 : Int}
    (hdb : DetailedBalance2 pi1 pi2 w12 w21) (p1 p2 : Int) :
    pi1 * markovFlux2 p1 p2 w12 w21 = w21 * thermodynamicAffinity2 p1 p2 pi1 pi2 := by
  rw [markov_flux2_def, thermodynamic_affinity2_def]
  have hb := hdb.balance
  grind

/-- Schnakenberg Second-Law Non-Negative Entropy Production Theorem (Gold Pillar `3/3`):
    for ANY reversible Markov transition satisfying `DetailedBalance2 pi1 pi2 w12 w21` and ANY
    non-equilibrium state `(p1, p2)`, `0 ≤ entropyProdProxy2 p1 p2 pi1 pi2 w12 w21`! -/
theorem schnakenberg_entropy_production_nonneg {pi1 pi2 w12 w21 : Int}
    (hdb : DetailedBalance2 pi1 pi2 w12 w21) (p1 p2 : Int) :
    0 ≤ entropyProdProxy2 p1 p2 pi1 pi2 w12 w21 := by
  have hid := detailed_balance_flux_affinity_identity hdb p1 p2
  have hscaled :
      pi1 * entropyProdProxy2 p1 p2 pi1 pi2 w12 w21 =
        w21 * (thermodynamicAffinity2 p1 p2 pi1 pi2 * thermodynamicAffinity2 p1 p2 pi1 pi2) := by
    rw [entropy_prod_proxy2_def]
    calc
      pi1 * (markovFlux2 p1 p2 w12 w21 * thermodynamicAffinity2 p1 p2 pi1 pi2)
        = (pi1 * markovFlux2 p1 p2 w12 w21) * thermodynamicAffinity2 p1 p2 pi1 pi2 := by grind
      _ = w21 * (thermodynamicAffinity2 p1 p2 pi1 pi2 * thermodynamicAffinity2 p1 p2 pi1 pi2) := by
            rw [hid]; grind
  have hrhs :
      0 ≤ w21 * (thermodynamicAffinity2 p1 p2 pi1 pi2 * thermodynamicAffinity2 p1 p2 pi1 pi2) :=
    Int.mul_nonneg hdb.w21_nonneg (int_sq_nonneg (thermodynamicAffinity2 p1 p2 pi1 pi2))
  have hprod : 0 ≤ pi1 * entropyProdProxy2 p1 p2 pi1 pi2 w12 w21 := by omega
  by_cases hneg : entropyProdProxy2 p1 p2 pi1 pi2 w12 w21 < 0
  · have hlt : pi1 * entropyProdProxy2 p1 p2 pi1 pi2 w12 w21 < pi1 * 0 :=
      Int.mul_lt_mul_of_pos_left hneg hdb.pi1_pos
    omega
  · omega

theorem entropy_prod_proxy2_equilibrium_zero {pi1 pi2 w12 w21 : Int}
    (hdb : DetailedBalance2 pi1 pi2 w12 w21) :
    entropyProdProxy2 pi1 pi2 pi1 pi2 w12 w21 = 0 := by
  rw [entropy_prod_proxy2_def, markov_flux2_equilibrium_zero hdb]
  omega

theorem entropy_prod_proxy2_swap_states (p1 p2 pi1 pi2 w12 w21 : Int) :
    entropyProdProxy2 p2 p1 pi2 pi1 w21 w12 = entropyProdProxy2 p1 p2 pi1 pi2 w12 w21 := by
  rw [entropy_prod_proxy2_def, entropy_prod_proxy2_def,
      markov_flux2_antisymm, thermodynamic_affinity2_antisymm]
  grind

theorem entropy_prod_proxy2_scale_pop (c p1 p2 pi1 pi2 w12 w21 : Int) :
    entropyProdProxy2 (c * p1) (c * p2) pi1 pi2 w12 w21 =
      (c * c) * entropyProdProxy2 p1 p2 pi1 pi2 w12 w21 := by
  rw [entropy_prod_proxy2_def, entropy_prod_proxy2_def,
      markov_flux2_def, markov_flux2_def,
      thermodynamic_affinity2_def, thermodynamic_affinity2_def]
  grind

theorem entropy_prod_proxy2_scale_rates (c p1 p2 pi1 pi2 w12 w21 : Int) :
    entropyProdProxy2 p1 p2 pi1 pi2 (c * w12) (c * w21) =
      c * entropyProdProxy2 p1 p2 pi1 pi2 w12 w21 := by
  rw [entropy_prod_proxy2_def, entropy_prod_proxy2_def,
      markov_flux2_def, markov_flux2_def]
  grind

theorem detailed_balance2_scale_rates {c : Int} (hc : 0 ≤ c)
    {pi1 pi2 w12 w21 : Int} (hdb : DetailedBalance2 pi1 pi2 w12 w21) :
    DetailedBalance2 pi1 pi2 (c * w12) (c * w21) := by
  refine detailed_balance2_intro hdb.pi1_pos hdb.pi2_pos
    (Int.mul_nonneg hc hdb.w12_nonneg) (Int.mul_nonneg hc hdb.w21_nonneg) ?_
  have hb := hdb.balance
  grind

theorem detailed_balance2_add_rates
    {pi1 pi2 a12 a21 b12 b21 : Int}
    (ha : DetailedBalance2 pi1 pi2 a12 a21)
    (hb : DetailedBalance2 pi1 pi2 b12 b21) :
    DetailedBalance2 pi1 pi2 (a12 + b12) (a21 + b21) := by
  have w1 := ha.w12_nonneg; have w2 := hb.w12_nonneg
  have v1 := ha.w21_nonneg; have v2 := hb.w21_nonneg
  have ba := ha.balance; have bb := hb.balance
  exact detailed_balance2_intro ha.pi1_pos ha.pi2_pos (by omega) (by omega) (by grind)

theorem dephase_bloch_compose (k1 s1 k2 s2 : Int) (r : Vec3) :
    dephaseBloch k2 s2 (dephaseBloch k1 s1 r) =
      dephaseBloch (k2 * k1) (s2 * s1) r := by
  rw [dephase_bloch_def, dephase_bloch_def, dephase_bloch_def]
  exact vec3_ext (by grind) (by grind) (by grind)

theorem dephase_bloch_full_collapse_xy (scale : Int) (r : Vec3) :
    dephaseBloch 0 scale r = ⟨0, 0, scale * r.z⟩ := by
  rw [dephase_bloch_def]
  exact vec3_ext (by grind) (by grind) rfl

theorem schrodinger_det2_uncorrelated (va vb : Int) :
    schrodingerDet2 va vb 0 = va * vb := by
  rw [schrodinger_det2_def]
  omega

theorem schrodinger_det2_cov_even (va vb cov : Int) :
    schrodingerDet2 va vb (-cov) = schrodingerDet2 va vb cov := by
  rw [schrodinger_det2_def, schrodinger_det2_def]
  grind

end Tengai.Physics
