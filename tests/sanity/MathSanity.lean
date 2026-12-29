import Tengai
import TengaiSolver

/-!
# Concrete Positive & Negative Semantic Sanity Checks Across All 7 Mature Tengai Cones

Guards against "valid proof of the wrong definition" (Bucket B errors): proves concrete positive
AND negative ground-truth witnesses for `@[irreducible]` Nouns across Arithmetic, Combinatorics,
Algebra, Bounds/Optimization, 3D Geometry (`SO(3)` / `SE(3)`), Surgical Robotics & Control, and
Symplectic / Relativistic / Electromagnetic Physics, plus live nameless `by tengai` / `by tengai?`,
`#tengai_search`, and `#tengai_disprove` verification.
-/

open Tengai.Arithmetic
open Tengai.Combinatorics
open Tengai.Algebra
open Tengai.Bounds
open Tengai.Geometry
open Tengai.Robotics
open Tengai.Physics

-- 1. Arithmetic & Modular
example : IsPrime 2 := is_prime_two
example : IsPrime 5 := is_prime_five
example : IsPrime 7 := is_prime_seven
example : ¬ IsPrime 0 := not_is_prime_zero
example : ¬ IsPrime 1 := not_is_prime_one
example : ¬ IsPrime 4 := not_is_prime_four
example : Even 0 := even_zero
example : Odd 1 := odd_one
example : ¬ Odd 2 := fun h => even_not_odd even_two h
example : Dvd 3 6 := dvd_of_mod_zero rfl
example : ¬ Dvd 4 6 := fun h => by have e := dvd_mod_zero h; omega
example : powNat 2 5 = 32 := by
  rw [pow_nat_succ, pow_nat_succ, pow_nat_succ, pow_nat_succ, pow_nat_succ, pow_nat_zero]

-- 2. Combinatorics & Graph Theory
example : triSum 4 = 10 := by rw [tri_sum_succ, tri_sum_succ, tri_sum_succ, tri_sum_succ, tri_sum_zero]
example : oddSum 4 = 16 := by rw [sum_first_odds]
example : cubeSum 3 = 36 := by rw [nicomachus_cube_sum, tri_sum_succ, tri_sum_succ, tri_sum_succ, tri_sum_zero]
example : fib 5 = 5 := by rw [fib_add_two 3, fib_add_two 2, fib_three, fib_two]
example : choose 5 2 = 10 := by
  rw [choose_two_succ_eq_tri 4, tri_sum_succ, tri_sum_succ, tri_sum_succ, tri_sum_succ, tri_sum_zero]
example : binomRowSum 5 = 32 := by
  rw [binom_row_sum_eq_pow_two, pow_nat_succ, pow_nat_succ, pow_nat_succ, pow_nat_succ, pow_nat_succ, pow_nat_zero]
example : ¬ PlanarGraph 5 10 7 := fun hp => k5_not_planar 7 hp
example : ¬ BipartitePlanar 6 9 5 := fun hbp => k33_not_bipartite_planar 5 hbp

-- 3. Algebra: Gaussian, Pell, Quaternions & SL(2, Z)
example : SumTwoSq 5 := sum_two_sq_intro 2 1
example : ¬ SumTwoSq 3 := fun h => sum_two_sq_not_mod_four_three h (mod_eq_refl 4 3)
example : ¬ SumTwoSq 6 := Tengai.Negative.cx_not_sum_two_sq_six.2
example : DiffTwoSq 5 := diff_two_sq_of_odd (odd_two_mul_add_one 2)
example : ¬ DiffTwoSq 2 := Tengai.Negative.cx_sum_two_sq_not_diff_two_sq_two.2
example : PythagoreanTriple 3 4 5 := pythagorean_intro rfl
example : mulQ unitIQ unitJQ = unitKQ := hamilton_ij_eq_k
example : mulQ unitJQ unitIQ ≠ unitKQ := by
  intro h
  rw [hamilton_ji_eq_neg_k, neg_q_def, unit_kq_def] at h
  have hz := congrArg Quat.z h
  dsimp only at hz
  omega
example : ScaledRotorQ ⟨1, 2, 2, 0⟩ 3 := scaled_rotor_intro (by omega) (by rw [norm_sq_q_def]; decide)
example : IsSL2 ⟨2, 1, 1, 1⟩ := sl2_intro (by rw [det2_def]; decide)
example : IsSymplectic2 ⟨2, 1, 1, 1⟩ := (symplectic2_iff_sl2 _).mpr (sl2_intro (by rw [det2_def]; decide))

-- 4. Bounds & Convex Optimization
example : clampInt (-5) 5 12 = 5 := by rw [clamp_int_def]; decide
example : softThresh 3 10 = 7 := by rw [soft_thresh_pos_zone (by omega) (by omega)]; decide
example : softThresh 3 (-2) = 0 := soft_thresh_deadzone (by omega) (by omega)
example : twiceHuber 1 10 = 19 := Tengai.Negative.cx_huber_outlier_strictly_below_l2.1

-- 5. 3D Geometry: Vec3, SO(3) & SE(3)
example : cross3 e1V3 e2V3 = e3V3 := cross3_basis_e1_e2
example : ScaledSO3 (quatToMat3 ⟨1, 2, 2, 0⟩) (normSqQ ⟨1, 2, 2, 0⟩) :=
  @quat_to_mat3_scaled_so3 ⟨1, 2, 2, 0⟩ (by rw [norm_sq_q_def]; decide)
example : ValidPose3 idPose3 := valid_pose3_id

-- 6. Minimally Invasive Surgical Robotics & Nonlinear Control
example : TrocarSafeClearance (rcmShaftPoint ⟨10, 20, 30⟩ ⟨1, 2, -1⟩ (-4))
            (rcmShaftPoint ⟨10, 20, 30⟩ ⟨1, 2, -1⟩ 7) ⟨10, 20, 30⟩ 0 :=
  rcm_pivoting_always_safe ⟨10, 20, 30⟩ ⟨1, 2, -1⟩ (-4) 7 0 (by omega)
example : GimbalLocked ⟨1, 2, 3⟩ ⟨1, 2, 3⟩ := gimbal_locked_self ⟨1, 2, 3⟩
example : Hurwitz3 1 3 3 1 := hurwitz3_intro (by omega) (by omega) (by omega) (by omega) (by omega)
example : ¬ Hurwitz3 1 1 1 2 := fun h => by
  have hr := hurwitz3_routh_margin h
  omega

-- 7. Classical, Symplectic, Relativistic & Electromagnetic Physics
example : verletShadowEnergy 1 1 (leapfrogStep 1 1 ⟨3, 4⟩) = verletShadowEnergy 1 1 ⟨3, 4⟩ :=
  leapfrog_shadow_energy_conserved 1 1 ⟨3, 4⟩
example : ScaledLorentzParams 5 4 3 := lorentz_params_three_four_five
example : Timelike ⟨5, 3, 0, 0⟩ := timelike_intro (by rw [minkowski_sq_def]; decide)
example : Nullcone ⟨5, 3, 4, 0⟩ := nullcone_intro (by rw [minkowski_sq_def]; decide)
example : Spacelike ⟨3, 5, 0, 0⟩ := spacelike_intro (by rw [minkowski_sq_def]; decide)
example : dot3 ⟨2, -3, 1⟩ (lorentzEMForce 5 ⟨2, -3, 1⟩ ⟨zeroV3, ⟨4, 1, -2⟩⟩) = 0 :=
  magnetic_only_zero_power 5 ⟨2, -3, 1⟩ ⟨4, 1, -2⟩

-- 8. Live Nameless Multi-Cone Synthesis (`by tengai` & `by tengai?`, ZERO theorem names!)
theorem cross_cone_demo_nameless (z : GaussianInt) (n : Nat) (hz : NormGI z (2 * n)) (hd3 : Dvd 3 n) :
    Dvd 9 (n * 5) := by
  have hs2n : SumTwoSq (2 * n) := by tengai
  have hsn : SumTwoSq n := by tengai
  have hd9 : Dvd 9 n := by tengai
  tengai

/-- Nameless Surgical Robotics Synthesis: proves that any surgical shaft pivoting through the abdominal
    trocar stays strictly within trocar clearance even after an arbitrary 3D `SE(3)` rigid camera/patient
    frame transformation `T` — without citing a single theorem name! -/
theorem surgical_rcm_se3_safety_nameless
    (T : Pose3) (hT : ValidPose3 T) (trocar dir : Vec3) (b t radSq : Int) (hr : 0 ≤ radSq) :
    TrocarSafeClearance
      (applyPose3 T (rcmShaftPoint trocar dir b))
      (applyPose3 T (rcmShaftPoint trocar dir t))
      (applyPose3 T trocar)
      ((T.scale * T.scale) * radSq) := by
  have hlocal : TrocarSafeClearance (rcmShaftPoint trocar dir b) (rcmShaftPoint trocar dir t) trocar radSq := by
    tengai?
  tengai

/-- Nameless Control Barrier & Relativistic Causality Synthesis via `by tengai`. -/
theorem cbf_and_relativity_nameless
    {s a : Int} {h : Nat → Int} (hc : DiscreteCBF s a h) (n : Nat)
    {g bg sc : Int} (hl : ScaledLorentzParams g bg sc) (e : Event4) (ht : Timelike e) :
    0 ≤ h n ∧ Timelike (lorentzBoostX g bg sc e) := by
  tengai

-- 9. Live `#tengai_search` Noun-indexed discovery
#tengai_search TrocarSafeClearance
#tengai_search DiscreteCBF
#tengai_search verletShadowEnergy

-- 10. Live `#tengai_disprove` counterexample verification across pure & specialist cones
#tengai_disprove (∀ n : Nat, ¬ ModEq 4 n 3 → SumTwoSq n)
#tengai_disprove (∀ n : Nat, SumTwoSq n → DiffTwoSq n)
#tengai_disprove (∀ p : Nat, IsPrime p → Odd p)
#tengai_disprove (∀ a3 a2 a1 a0 : Int, 0 < a3 → 0 < a2 → 0 < a1 → 0 < a0 → Hurwitz3 a3 a2 a1 a0)
#tengai_disprove (∀ s : Int, ScaledLorentzParams 1 2 s)
#tengai_disprove (∀ lo hi x y : Int, clampInt lo hi (x + y) = clampInt lo hi x + clampInt lo hi y)
#tengai_disprove (∀ A B : Mat3, mulM3 A B = mulM3 B A)
