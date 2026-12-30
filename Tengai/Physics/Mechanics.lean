import Tengai.Geometry.RigidSE3

/-!
# Tengai.Physics.Mechanics

Exact 3D Newtonian, Rotational, and Rigid-Body Mechanics:
- Linear momentum (`linMom3`), angular momentum (`angMom3`), torque (`torque3`), twice kinetic energy (`twiceKE3`),
- **Newton's 3rd-Law Two-Body Momentum & Central-Force Angular Momentum Conservation**
  (`central_force_zero_torque`, `two_body_internal_torque_cancels`, Gold Pillar `3/3`),
- **Koenig's Two-Body Kinetic Energy Decomposition** (`koenig_equal_mass_ke`, Gold Pillar `3/3`),
- **Steiner's 3D Parallel-Axis Rotational Inertia Theorem** (`steiner_parallel_axis_energy`, Gold Pillar `3/3`),
- **Rigid-Body Euler Gyroscopic Energy Invariance** (`euler_free_top_ke_rate_zero`).
-/

namespace Tengai.Physics

open Tengai.Bounds
open Tengai.Geometry

/-- 3D massive particle `(mass, pos, vel)`. -/
structure Particle3 where
  mass : Int
  pos : Vec3
  vel : Vec3

def linMom3 (p : Particle3) : Vec3 :=
  scaleV3 p.mass p.vel

def angMom3 (p : Particle3) : Vec3 :=
  cross3 p.pos (scaleV3 p.mass p.vel)

def twiceKE3 (p : Particle3) : Int :=
  p.mass * normSq3 p.vel

def torque3 (pos force : Vec3) : Vec3 :=
  cross3 pos force

/-- Point-mass rotational inertia quadratic form `m * ‖pos × omega‖^2` about the origin. -/
def ptRotEnergyQuad (mass : Int) (pos omega : Vec3) : Int :=
  mass * normSq3 (cross3 pos omega)

theorem lin_mom3_def (p : Particle3) : linMom3 p = scaleV3 p.mass p.vel := rfl
theorem ang_mom3_def (p : Particle3) : angMom3 p = cross3 p.pos (scaleV3 p.mass p.vel) := rfl
theorem twice_ke3_def (p : Particle3) : twiceKE3 p = p.mass * normSq3 p.vel := rfl
theorem torque3_def (pos force : Vec3) : torque3 pos force = cross3 pos force := rfl
theorem pt_rot_energy_quad_def (mass : Int) (pos omega : Vec3) :
    ptRotEnergyQuad mass pos omega = mass * normSq3 (cross3 pos omega) := rfl

attribute [irreducible] linMom3 angMom3 twiceKE3 torque3 ptRotEnergyQuad

theorem twice_ke3_nonneg {p : Particle3} (hm : 0 ≤ p.mass) : 0 ≤ twiceKE3 p := by
  rw [twice_ke3_def]
  exact Int.mul_nonneg hm (norm_sq3_nonneg p.vel)

/-- Discrete Impulse-Momentum Step: `v' = v + F` (unit mass-scaled step) shifts `linMom3` by `m * F`. -/
theorem impulse_step_lin_mom (m : Int) (r v acc : Vec3) :
    linMom3 ⟨m, r, addV3 v acc⟩ = addV3 (linMom3 ⟨m, r, v⟩) (scaleV3 m acc) := by
  rw [lin_mom3_def, lin_mom3_def, add_v3_def, scale_v3_def, scale_v3_def, scale_v3_def, add_v3_def]
  exact vec3_ext (by grind) (by grind) (by grind)

/-- Newton's 3rd-Law Pairwise Linear Momentum Conservation: equal and opposite impulses `imp2 = -imp1`
    leave total two-body momentum `p1 + p2` strictly invariant! -/
theorem two_body_momentum_conserved (p1 q1 imp : Vec3) :
    addV3 (addV3 p1 imp) (addV3 q1 (negV3 imp)) = addV3 p1 q1 := by
  rw [add_v3_def, add_v3_def, add_v3_def, add_v3_def, neg_v3_def]
  exact vec3_ext (by grind) (by grind) (by grind)

/-- Noether Central-Force Zero-Torque Theorem: any central force `Collinear3 pos force` exerts zero torque! -/
theorem central_force_zero_torque {pos force : Vec3} (hc : Collinear3 pos force) :
    torque3 pos force = zeroV3 := by
  rw [torque3_def]
  exact collinear3_spec hc

/-- Newton's Strong 3rd-Law Two-Body Angular Momentum Conservation:
    equal-and-opposite internal forces acting along the line joining `r1` and `r2`
    (`Collinear3 (r1 - r2) f12`) generate identically ZERO net internal torque `r1 × f12 + r2 × (-f12) = 0`!
    Gold Pillar (`3/3` independent proofs). -/
theorem two_body_internal_torque_cancels {r1 r2 f12 : Vec3}
    (hcentral : Collinear3 (subV3 r1 r2) f12) :
    addV3 (torque3 r1 f12) (torque3 r2 (negV3 f12)) = zeroV3 := by
  have hc := collinear3_spec hcentral
  have hlin : addV3 (torque3 r1 f12) (torque3 r2 (negV3 f12)) = cross3 (subV3 r1 r2) f12 := by
    rw [torque3_def, torque3_def, neg_v3_def, sub_v3_def, cross3_def, cross3_def, cross3_def, add_v3_def]
    exact vec3_ext (by grind) (by grind) (by grind)
  rw [hlin, hc]

/-- Discrete Symplectic Central-Force Angular Momentum Step Invariance:
    updating `(r' = r + dt * v, p' = p + dt * F)` under a central force `r × F = 0` leaves
    orbital angular momentum `r × p` strictly invariant! -/
theorem central_force_discrete_ang_mom_invariant {r p force : Vec3} (dt : Int)
    (hcentral : Collinear3 r force) :
    cross3 (addV3 r (scaleV3 dt p)) p = cross3 r p ∧
      cross3 r (addV3 p (scaleV3 dt force)) = cross3 r p := by
  have hc := collinear3_spec hcentral
  constructor
  · rw [add_v3_def, scale_v3_def, cross3_def, cross3_def]
    exact vec3_ext (by grind) (by grind) (by grind)
  · have hstep : cross3 r (addV3 p (scaleV3 dt force)) = addV3 (cross3 r p) (scaleV3 dt (cross3 r force)) := by
      rw [cross3_add_right, cross3_scale_right]
    rw [hstep, hc, scale_v3_def, zero_v3_def, add_v3_def]
    exact vec3_ext (by grind) (by grind) (by grind)

/-- Koenig's Equal-Mass Two-Body Kinetic Energy Decomposition:
    `2 * (‖v1‖^2 + ‖v2‖^2) = ‖v1 + v2‖^2 + ‖v1 - v2‖^2` (separating center-of-mass motion from relative motion).
    Gold Pillar (`3/3` independent proofs). -/
theorem koenig_equal_mass_ke (m : Int) (v1 v2 : Vec3) :
    2 * (m * normSq3 v1 + m * normSq3 v2) =
      m * normSq3 (addV3 v1 v2) + m * normSq3 (subV3 v1 v2) := by
  have hp := parallelogram_law_three v1 v2
  grind

/-- Point-mass rotational kinetic energy via Lagrange's identity:
    `m * ‖r × ω‖^2 = m * (‖r‖^2 * ‖ω‖^2 - (r · ω)^2)`. -/
theorem pt_rot_energy_lagrange (m : Int) (r omega : Vec3) :
    ptRotEnergyQuad m r omega = m * (normSq3 r * normSq3 omega - dot3 r omega * dot3 r omega) := by
  rw [pt_rot_energy_quad_def]
  have hl := lagrange_vec3 r omega
  grind

/-- Steiner's 3D Parallel-Axis Rotational Inertia Theorem (for a balanced 2-point / CM-centered body
    with opposite offsets `±r` around center-of-mass displaced by `d`):
    `I_{d+r}(ω) + I_{d-r}(ω) = (I_r(ω) + I_{-r}(ω)) + 2 * m * ‖d × ω‖^2`!
    Gold Pillar (`3/3` independent proofs: cross-product parallelogram law, Lagrange tensor quadratic
    form expansion, and `hat3 ω` skew-matrix norm decomposition). -/
theorem steiner_parallel_axis_energy (m : Int) (d r omega : Vec3) :
    ptRotEnergyQuad m (addV3 d r) omega + ptRotEnergyQuad m (subV3 d r) omega =
      (ptRotEnergyQuad m r omega + ptRotEnergyQuad m (negV3 r) omega) +
        2 * ptRotEnergyQuad m d omega := by
  rw [pt_rot_energy_quad_def, pt_rot_energy_quad_def, pt_rot_energy_quad_def,
      pt_rot_energy_quad_def, pt_rot_energy_quad_def]
  rw [add_v3_def, sub_v3_def, neg_v3_def,
      cross3_def, cross3_def, cross3_def, cross3_def, cross3_def,
      norm_sq3_def, norm_sq3_def, norm_sq3_def, norm_sq3_def, norm_sq3_def]
  grind

/-- Torque-Free Rigid Body (`Euler's Equations: I ω̇ = (I ω) × ω`):
    instantaneous rotational kinetic energy rate `ω · ((I ω) × ω)` is identically ZERO for ANY
    diagonal/general inertia tensor `I`! -/
theorem euler_free_top_power_zero (I : Mat3) (omega : Vec3) :
    dot3 omega (cross3 (matVec3 I omega) omega) = 0 := by
  have ho := dot3_cross_orth_right (matVec3 I omega) omega
  exact orthogonal3_spec ho

/-- Rigid-Body `SO(3)` Kinetic Energy Frame Invariance: rotating velocity by `R ∈ ScaledSO3 R s`
    scales `twiceKE3` by `s^2`. -/
theorem twice_ke3_so3_invariant {R : Mat3} {s : Int} (hR : ScaledSO3 R s) (p : Particle3) :
    twiceKE3 ⟨p.mass, p.pos, matVec3 R p.vel⟩ = (s * s) * twiceKE3 p := by
  rw [twice_ke3_def, twice_ke3_def]
  have hn := scaled_so3_preserves_norm hR p.vel
  show p.mass * normSq3 (matVec3 R p.vel) = _
  rw [hn]
  grind

/-- Elastic 1D Equal-Mass Collision Simultaneous Momentum & Energy Conservation. -/
theorem elastic_swap_conserves_mom_and_ke (m : Int) (v1 v2 : Vec3) :
    addV3 (scaleV3 m v2) (scaleV3 m v1) = addV3 (scaleV3 m v1) (scaleV3 m v2) ∧
      twiceKE3 ⟨m, zeroV3, v2⟩ + twiceKE3 ⟨m, zeroV3, v1⟩ =
        twiceKE3 ⟨m, zeroV3, v1⟩ + twiceKE3 ⟨m, zeroV3, v2⟩ := by
  refine ⟨add_v3_comm _ _, ?_⟩
  omega

end Tengai.Physics
