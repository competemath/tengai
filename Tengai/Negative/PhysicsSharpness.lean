import Tengai.Physics.Mechanics
import Tengai.Physics.Symplectic
import Tengai.Physics.Relativity
import Tengai.Physics.ElectromagnetismWaves
import Tengai.Physics.QuantumThermodynamics

/-!
# Tengai.Negative.PhysicsSharpness

Classical, symplectic, relativistic, electromagnetic, quantum-Bloch, and statistical-thermodynamic
counterexamples & sharpness witnesses (imports ONLY `Tengai.Physics.*` — zero `Tengai.Robotics.*` loaded!).
-/

namespace Tengai.Negative

open Tengai.Geometry
open Tengai.Physics

/-- Explicit Euler Energy Conservation Failure Counterexample:
    for an undamped harmonic oscillator (`ω^2 = 1`, step `h = 1`, initial state `q = 1, p = 0`),
    true energy starts at `1`, yet Explicit Euler jumps to energy `2 ≠ 1` in ONE step! -/
theorem cx_explicit_euler_gains_energy :
    harmEnergy 1 ⟨1, 0⟩ = 1 ∧
      harmEnergy 1 (eulerStep 1 1 ⟨1, 0⟩) = 2 ∧
      harmEnergy 1 (eulerStep 1 1 ⟨1, 0⟩) ≠ harmEnergy 1 ⟨1, 0⟩ := by
  have h0 : harmEnergy 1 ⟨1, 0⟩ = 1 := by rw [harm_energy_def]; rfl
  have h1 : harmEnergy 1 (eulerStep 1 1 ⟨1, 0⟩) = 2 := by
    rw [euler_harm_energy_growth, h0]; rfl
  exact ⟨h0, h1, by rw [h0, h1]; omega⟩

/-- Symplectic Leapfrog Super-CFL Instability Counterexample:
    when `h^2 * ω^2 = 9 > 4` (`h = 3, ω^2 = 1`), the shadow Hamiltonian at `(q = 2, p = -3)` becomes negative! -/
theorem cx_verlet_above_cfl_indefinite :
    verletShadowEnergy 3 1 ⟨2, -3⟩ < 0 ∧ ¬ (0 ≤ 4 * verletShadowEnergy 3 1 ⟨2, -3⟩) := by
  rw [verlet_shadow_energy_def]
  decide

/-- Non-Central Force Breaks Orbital Angular Momentum Conservation:
    transverse force `F = e2V3` at position `r = e1V3` produces nonzero torque `torque3 e1V3 e2V3 = e3V3 ≠ 0`. -/
theorem cx_noncentral_force_nonzero_torque :
    torque3 e1V3 e2V3 ≠ zeroV3 := by
  intro hz
  rw [torque3_def, cross3_basis_e1_e2, e3_v3_def, zero_v3_def] at hz
  have h3 := congrArg Vec3.z hz
  dsimp only at h3
  omega

/-- Minkowski Spacelike Separation Counterexample: `(ct = 1, x = 2, 0, 0)` has `0 < ct`,
    yet is `Spacelike` (`minkowskiSq = -3 < 0`), NOT `Timelike`! -/
theorem cx_spacelike_not_timelike :
    (0 : Int) < 1 ∧ Spacelike ⟨1, 2, 0, 0⟩ ∧ ¬ Timelike ⟨1, 2, 0, 0⟩ := by
  refine ⟨by omega, spacelike_intro (by rw [minkowski_sq_def]; decide), ?_⟩
  intro ht
  have hp := timelike_spec ht
  rw [minkowski_sq_def] at hp
  dsimp only at hp
  omega

/-- Superluminal Boost Invalidity Counterexample: `(g = 1, bg = 2)` (`v = 2c > c`) admits NO valid
    `ScaledLorentzParams 1 2 s` for any `s : Int`! -/
theorem cx_superluminal_boost_impossible (s : Int) :
    ¬ ScaledLorentzParams 1 2 s := by
  intro hl
  have hb := lorentz_subluminal_bound hl
  omega

/-- Minkowski Null-Ray Non-Linearity Counterexample: two nonzero null vectors `(1, 1, 0, 0)` and
    `(1, -1, 0, 0)` sum to a strictly `Timelike` vector `(2, 0, 0, 0)`! -/
theorem cx_two_null_rays_sum_to_timelike :
    Nullcone ⟨1, 1, 0, 0⟩ ∧ Nullcone ⟨1, -1, 0, 0⟩ ∧
      Timelike (addE4 ⟨1, 1, 0, 0⟩ ⟨1, -1, 0, 0⟩) ∧
      ¬ Nullcone (addE4 ⟨1, 1, 0, 0⟩ ⟨1, -1, 0, 0⟩) := by
  refine ⟨nullcone_intro (by rw [minkowski_sq_def]; rfl),
          nullcone_intro (by rw [minkowski_sq_def]; rfl),
          timelike_intro (by rw [add_e4_def, minkowski_sq_def]; decide), ?_⟩
  intro hn
  have hz := nullcone_spec hn
  rw [add_e4_def, minkowski_sq_def] at hz
  dsimp only at hz
  omega

/-- Pure Electrostatic Near-Field Zero-Poynting Counterexample:
    `F = ⟨e1V3, zeroV3⟩` has positive energy `emTwiceEnergy F = 1 > 0`, yet `poyntingVec F = zeroV3`! -/
theorem cx_electrostatic_zero_poynting :
    0 < emTwiceEnergy ⟨e1V3, zeroV3⟩ ∧
      4 * normSq3 (poyntingVec ⟨e1V3, zeroV3⟩) <
        emTwiceEnergy ⟨e1V3, zeroV3⟩ * emTwiceEnergy ⟨e1V3, zeroV3⟩ := by
  rw [em_twice_energy_def, poynting_vec_def, e1_v3_def, zero_v3_def,
      cross3_def, norm_sq3_def, norm_sq3_def, norm_sq3_def]
  decide

/-- Quantum Dephasing Decoherence Counterexample:
    equatorial pure qubit `e1V3` (`blochPurityDeficit e1V3 1 = 0`) subjected to complete transverse
    dephasing (`keep = 0, scale = 1`) loses purity (`blochPurityDeficit (dephaseBloch 0 1 e1V3) 1 = 1 > 0`)! -/
theorem cx_dephasing_destroys_equatorial_purity :
    blochPurityDeficit e1V3 1 = 0 ∧
      blochPurityDeficit (dephaseBloch 0 1 e1V3) 1 = 1 ∧
      blochPurityDeficit (dephaseBloch 0 1 e1V3) 1 ≠ 0 := by
  rw [bloch_purity_deficit_def, bloch_purity_deficit_def, dephase_bloch_def, e1_v3_def, norm_sq3_def, norm_sq3_def]
  decide

/-- Non-Detailed-Balance Negative Entropy-Proxy Counterexample:
    driving rates `w12 = 0, w21 = 2` against `pi1 = 1, pi2 = 1` at `(p1 = 2, p2 = 1)` violates
    `DetailedBalance2 1 1 0 2` and yields `entropyProdProxy2 2 1 1 1 0 2 = -2 < 0`! -/
theorem cx_broken_detailed_balance_neg_proxy :
    ¬ DetailedBalance2 1 1 0 2 ∧ entropyProdProxy2 2 1 1 1 0 2 < 0 := by
  refine ⟨?_, by rw [entropy_prod_proxy2_def, markov_flux2_def, thermodynamic_affinity2_def]; decide⟩
  intro hdb
  have hb := hdb.balance
  omega

end Tengai.Negative
