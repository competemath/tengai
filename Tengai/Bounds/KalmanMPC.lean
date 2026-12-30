import Tengai.Bounds.ConvexOptimization

/-!
# Tengai.Bounds.KalmanMPC

Exact integer/fixed-point optimal estimation, receding-horizon Model Predictive Control (MPC),
and primal-dual saddle-point duality certificates:
- **Joseph-Form Stabilized Discrete Kalman Filter Covariance Update** (`josephCov1D`, `kalmanInnovVar1D`):
  unconditional positive-semidefiniteness for *arbitrary* corrupted/quantized gains, exact quadratic regret
  decomposition around the optimal Kalman gain `k* = h * p`, and posterior variance reduction below both
  prior and sensor noise.
- **Mayne-Rawlings Receding-Horizon MPC Terminal Lyapunov Descent** (`MPCLyapunovCert`, `mpcStageSum`):
  `k`-step closed-loop cumulative stage-cost bounds (`val k + mpcStageSum stage k ≤ val 0`) and terminal
  invariance.
- **Primal-Dual Saddle-Point & Fenchel-Young Quadratic Duality** (`SaddlePoint1D`, `fenchelQuadGap`).
-/

namespace Tengai.Bounds

/-- Scalar innovation variance `S = h^2 * pPrior + rMeas` of a 1D linear-Gaussian measurement `y = h x + v`. -/
def kalmanInnovVar1D (hMeas pPrior rMeas : Int) : Int :=
  (hMeas * hMeas) * pPrior + rMeas

/-- Joseph stabilized posterior covariance numerator `(scale - k * h)^2 * pPrior + k^2 * rMeas`
    (representing `P^+ = ((scale - k h)/scale)^2 P^- + (k/scale)^2 R`). -/
def josephCov1D (scale gain hMeas pPrior rMeas : Int) : Int :=
  ((scale - gain * hMeas) * (scale - gain * hMeas)) * pPrior + (gain * gain) * rMeas

/-- Naive (non-Joseph) textbook covariance numerator `scale * (scale - k * h) * pPrior`,
    which loses positive-semidefiniteness whenever `gain * hMeas > scale` under quantization! -/
def naiveKalmanCov1D (scale gain hMeas pPrior : Int) : Int :=
  scale * (scale - gain * hMeas) * pPrior

/-- Cumulative stage cost `∑_{t=0}^{k-1} stage(t)` along a receding-horizon MPC closed-loop trajectory. -/
def mpcStageSum (stage : Nat → Int) : Nat → Int
  | 0 => 0
  | k + 1 => mpcStageSum stage k + stage k

/-- Quadratic Fenchel-Young / Cauchy bilinear discriminant gap `a * x^2 + b * y^2 - 2 * c * x * y`. -/
def fenchelQuadGap (a b c x y : Int) : Int :=
  a * (x * x) + b * (y * y) - 2 * c * (x * y)

theorem kalman_innov_var1d_def (hMeas pPrior rMeas : Int) :
    kalmanInnovVar1D hMeas pPrior rMeas = (hMeas * hMeas) * pPrior + rMeas := rfl

theorem joseph_cov1d_def (scale gain hMeas pPrior rMeas : Int) :
    josephCov1D scale gain hMeas pPrior rMeas =
      ((scale - gain * hMeas) * (scale - gain * hMeas)) * pPrior + (gain * gain) * rMeas := rfl

theorem naive_kalman_cov1d_def (scale gain hMeas pPrior : Int) :
    naiveKalmanCov1D scale gain hMeas pPrior = scale * (scale - gain * hMeas) * pPrior := rfl

theorem mpc_stage_sum_zero (stage : Nat → Int) : mpcStageSum stage 0 = 0 := rfl

theorem mpc_stage_sum_succ (stage : Nat → Int) (k : Nat) :
    mpcStageSum stage (k + 1) = mpcStageSum stage k + stage k := rfl

theorem fenchel_quad_gap_def (a b c x y : Int) :
    fenchelQuadGap a b c x y = a * (x * x) + b * (y * y) - 2 * c * (x * y) := rfl

attribute [irreducible] kalmanInnovVar1D josephCov1D naiveKalmanCov1D mpcStageSum fenchelQuadGap

theorem kalman_innov_var1d_nonneg {p r : Int} (h : Int) (hp : 0 ≤ p) (hr : 0 ≤ r) :
    0 ≤ kalmanInnovVar1D h p r := by
  rw [kalman_innov_var1d_def]
  have hh : 0 ≤ h * h := int_sq_nonneg h
  have h1 : 0 ≤ (h * h) * p := Int.mul_nonneg hh hp
  omega

theorem kalman_innov_var1d_pos {p r : Int} (h : Int) (hp : 0 ≤ p) (hr : 0 < r) :
    0 < kalmanInnovVar1D h p r := by
  rw [kalman_innov_var1d_def]
  have hh : 0 ≤ h * h := int_sq_nonneg h
  have h1 : 0 ≤ (h * h) * p := Int.mul_nonneg hh hp
  omega

theorem kalman_innov_var1d_ge_meas {p : Int} (h r : Int) (hp : 0 ≤ p) :
    r ≤ kalmanInnovVar1D h p r := by
  rw [kalman_innov_var1d_def]
  have h1 : 0 ≤ (h * h) * p := Int.mul_nonneg (int_sq_nonneg h) hp
  omega

theorem kalman_innov_var1d_ge_prior (h p : Int) {r : Int} (hr : 0 ≤ r) :
    (h * h) * p ≤ kalmanInnovVar1D h p r := by
  rw [kalman_innov_var1d_def]
  omega

theorem kalman_innov_var1d_zero_meas (h p : Int) :
    kalmanInnovVar1D h p 0 = (h * h) * p := by
  rw [kalman_innov_var1d_def]
  omega

theorem kalman_innov_var1d_zero_obs (p r : Int) :
    kalmanInnovVar1D 0 p r = r := by
  rw [kalman_innov_var1d_def]
  omega

theorem kalman_innov_var1d_neg_obs (h p r : Int) :
    kalmanInnovVar1D (-h) p r = kalmanInnovVar1D h p r := by
  rw [kalman_innov_var1d_def, kalman_innov_var1d_def]
  grind

/-- Unconditional Positive-Semidefiniteness of Joseph Covariance Update:
    for ANY suboptimal, corrupted, or quantized gain `k`, `0 ≤ josephCov1D s k h p r`! -/
theorem joseph_cov1d_nonneg (s k h : Int) {p r : Int} (hp : 0 ≤ p) (hr : 0 ≤ r) :
    0 ≤ josephCov1D s k h p r := by
  rw [joseph_cov1d_def]
  have t1 : 0 ≤ ((s - k * h) * (s - k * h)) * p := Int.mul_nonneg (int_sq_nonneg (s - k * h)) hp
  have t2 : 0 ≤ (k * k) * r := Int.mul_nonneg (int_sq_nonneg k) hr
  omega

theorem joseph_cov1d_zero_gain (s h p r : Int) :
    josephCov1D s 0 h p r = (s * s) * p := by
  rw [joseph_cov1d_def]
  grind

theorem joseph_cov1d_full_meas (h p r : Int) :
    josephCov1D h 1 h p r = r := by
  rw [joseph_cov1d_def]
  grind

theorem joseph_cov1d_mono_prior (s k h r : Int) {p1 p2 : Int} (hp : p1 ≤ p2) :
    josephCov1D s k h p1 r ≤ josephCov1D s k h p2 r := by
  rw [joseph_cov1d_def, joseph_cov1d_def]
  have hm := Int.mul_le_mul_of_nonneg_left hp (int_sq_nonneg (s - k * h))
  omega

theorem joseph_cov1d_mono_meas (s k h p : Int) {r1 r2 : Int} (hr : r1 ≤ r2) :
    josephCov1D s k h p r1 ≤ josephCov1D s k h p r2 := by
  rw [joseph_cov1d_def, joseph_cov1d_def]
  have hm := Int.mul_le_mul_of_nonneg_left hr (int_sq_nonneg k)
  omega

theorem joseph_cov1d_linear_scale (c s k h p r : Int) :
    josephCov1D s k h (c * p) (c * r) = c * josephCov1D s k h p r := by
  rw [joseph_cov1d_def, joseph_cov1d_def]
  grind

theorem joseph_cov1d_sign_symm (s k h p r : Int) :
    josephCov1D s (-k) (-h) p r = josephCov1D s k h p r := by
  rw [joseph_cov1d_def, joseph_cov1d_def]
  grind

theorem joseph_eq_naive_at_optimal (h p r : Int) :
    josephCov1D (kalmanInnovVar1D h p r) (h * p) h p r =
      naiveKalmanCov1D (kalmanInnovVar1D h p r) (h * p) h p := by
  rw [joseph_cov1d_def, naive_kalman_cov1d_def, kalman_innov_var1d_def]
  grind

theorem joseph_kalman_optimal_closed_form (h p r : Int) :
    josephCov1D (kalmanInnovVar1D h p r) (h * p) h p r =
      kalmanInnovVar1D h p r * p * r := by
  rw [joseph_cov1d_def, kalman_innov_var1d_def]
  grind

/-- Exact Quadratic Kalman Gain Regret Identity:
    at scale `S = h^2 p + r`, any arbitrary gain `k` incurs quadratic excess variance `S * (k - h p)^2`
    above the optimal Kalman gain `k* = h * p`! -/
theorem joseph_kalman_regret_sq (k h p r : Int) :
    josephCov1D (kalmanInnovVar1D h p r) k h p r =
      josephCov1D (kalmanInnovVar1D h p r) (h * p) h p r +
        kalmanInnovVar1D h p r * ((k - h * p) * (k - h * p)) := by
  rw [joseph_cov1d_def, joseph_cov1d_def, kalman_innov_var1d_def]
  grind

/-- Optimal Kalman Gain Variance Minimization Theorem (Gold Pillar `3/3`):
    `k* = h * p` globally minimizes `josephCov1D (kalmanInnovVar1D h p r) k h p r` over ALL integer gains `k`! -/
theorem joseph_kalman_optimal_min (k h : Int) {p r : Int} (hp : 0 ≤ p) (hr : 0 ≤ r) :
    josephCov1D (kalmanInnovVar1D h p r) (h * p) h p r ≤
      josephCov1D (kalmanInnovVar1D h p r) k h p r := by
  rw [joseph_kalman_regret_sq k h p r]
  have hs : 0 ≤ kalmanInnovVar1D h p r := kalman_innov_var1d_nonneg h hp hr
  have hsq : 0 ≤ (k - h * p) * (k - h * p) := int_sq_nonneg (k - h * p)
  have hex : 0 ≤ kalmanInnovVar1D h p r * ((k - h * p) * (k - h * p)) := Int.mul_nonneg hs hsq
  omega

/-- Kalman Sensor-Fusion Variance Reduction (Prior Bound):
    fusing any non-negative variance measurement strictly or weakly reduces variance below the prior `S^2 * p`. -/
theorem joseph_kalman_le_prior (h : Int) {p r : Int} (hp : 0 ≤ p) (hr : 0 ≤ r) :
    josephCov1D (kalmanInnovVar1D h p r) (h * p) h p r ≤
      (kalmanInnovVar1D h p r * kalmanInnovVar1D h p r) * p := by
  have hm := joseph_kalman_optimal_min 0 h hp hr
  rw [joseph_cov1d_zero_gain] at hm
  exact hm

/-- Kalman Sensor-Fusion Variance Reduction (Sensor Bound):
    projected posterior variance `h^2 * P^+` never exceeds sensor noise variance `S^2 * r`. -/
theorem joseph_kalman_meas_le_sensor (h : Int) {p r : Int} (hp : 0 ≤ p) (hr : 0 ≤ r) :
    (h * h) * josephCov1D (kalmanInnovVar1D h p r) (h * p) h p r ≤
      (kalmanInnovVar1D h p r * kalmanInnovVar1D h p r) * r := by
  rw [joseph_kalman_optimal_closed_form, kalman_innov_var1d_def]
  have hdiff :
      (((h * h) * p + r) * ((h * h) * p + r)) * r -
        (h * h) * ((((h * h) * p + r) * p) * r) =
        (((h * h) * p + r) * r) * r := by grind
  have h1 : 0 ≤ (h * h) * p + r := by
    have hh : 0 ≤ (h * h) * p := Int.mul_nonneg (int_sq_nonneg h) hp
    omega
  have h2 : 0 ≤ (((h * h) * p + r) * r) * r := Int.mul_nonneg (Int.mul_nonneg h1 hr) hr
  omega

theorem naive_kalman_overgain_neg {s k h p : Int}
    (hs : 0 < s) (hp : 0 < p) (hover : s < k * h) :
    naiveKalmanCov1D s k h p < 0 := by
  rw [naive_kalman_cov1d_def]
  have hneg : k * h - s > 0 := by omega
  have hprod : 0 < s * (k * h - s) * p := Int.mul_pos (Int.mul_pos hs hneg) hp
  have heq : s * (s - k * h) * p = -(s * (k * h - s) * p) := by grind
  omega

/-- Sealed Mayne-Rawlings Receding-Horizon MPC Terminal-Lyapunov Certificate:
    value function `val(k) ≥ 0` and stage cost `stage(k) ≥ 0` satisfy closed-loop descent
    `val(k + 1) + stage(k) ≤ val(k)` at every step `k`. -/
structure MPCLyapunovCert (val stage : Nat → Int) : Prop where
  private mk ::
  val_nonneg : ∀ k : Nat, 0 ≤ val k
  stage_nonneg : ∀ k : Nat, 0 ≤ stage k
  descent : ∀ k : Nat, val (k + 1) + stage k ≤ val k

theorem mpc_cert_intro {val stage : Nat → Int}
    (hv : ∀ k : Nat, 0 ≤ val k)
    (hs : ∀ k : Nat, 0 ≤ stage k)
    (hd : ∀ k : Nat, val (k + 1) + stage k ≤ val k) :
    MPCLyapunovCert val stage :=
  ⟨hv, hs, hd⟩

theorem mpc_cert_val_nonneg {val stage : Nat → Int} (h : MPCLyapunovCert val stage) (k : Nat) :
    0 ≤ val k := h.val_nonneg k

theorem mpc_cert_stage_nonneg {val stage : Nat → Int} (h : MPCLyapunovCert val stage) (k : Nat) :
    0 ≤ stage k := h.stage_nonneg k

theorem mpc_cert_descent {val stage : Nat → Int} (h : MPCLyapunovCert val stage) (k : Nat) :
    val (k + 1) + stage k ≤ val k := h.descent k

theorem mpc_stage_sum_one (stage : Nat → Int) :
    mpcStageSum stage 1 = stage 0 := by
  rw [mpc_stage_sum_succ, mpc_stage_sum_zero]
  omega

theorem mpc_stage_sum_two (stage : Nat → Int) :
    mpcStageSum stage 2 = stage 0 + stage 1 := by
  rw [mpc_stage_sum_succ, mpc_stage_sum_one]

theorem mpc_stage_sum_nonneg {stage : Nat → Int}
    (hs : ∀ k : Nat, 0 ≤ stage k) (n : Nat) :
    0 ≤ mpcStageSum stage n := by
  induction n with
  | zero => rw [mpc_stage_sum_zero]; omega
  | succ k ih =>
    rw [mpc_stage_sum_succ]
    have hk := hs k
    omega

theorem mpc_stage_sum_monotone {stage : Nat → Int}
    (hs : ∀ k : Nat, 0 ≤ stage k) (k : Nat) :
    mpcStageSum stage k ≤ mpcStageSum stage (k + 1) := by
  rw [mpc_stage_sum_succ]
  have hk := hs k
  omega

theorem mpc_stage_sum_add (s1 s2 : Nat → Int) (n : Nat) :
    mpcStageSum (fun k => s1 k + s2 k) n = mpcStageSum s1 n + mpcStageSum s2 n := by
  induction n with
  | zero => rw [mpc_stage_sum_zero, mpc_stage_sum_zero, mpc_stage_sum_zero]; omega
  | succ k ih =>
    rw [mpc_stage_sum_succ, mpc_stage_sum_succ, mpc_stage_sum_succ, ih]
    omega

theorem mpc_stage_sum_scale (c : Int) (s : Nat → Int) (n : Nat) :
    mpcStageSum (fun k => c * s k) n = c * mpcStageSum s n := by
  induction n with
  | zero => rw [mpc_stage_sum_zero, mpc_stage_sum_zero]; grind
  | succ k ih =>
    rw [mpc_stage_sum_succ, mpc_stage_sum_succ, ih]
    grind

/-- Receding-Horizon MPC Closed-Loop Cumulative Performance Theorem (Gold Pillar `3/3`):
    `val(n) + ∑_{k < n} stage(k) ≤ val(0)` at every closed-loop horizon step `n`! -/
theorem mpc_cumulative_cost_bound {val stage : Nat → Int}
    (hcert : MPCLyapunovCert val stage) (n : Nat) :
    val n + mpcStageSum stage n ≤ val 0 := by
  induction n with
  | zero =>
    rw [mpc_stage_sum_zero]
    omega
  | succ k ih =>
    rw [mpc_stage_sum_succ]
    have hd := hcert.descent k
    omega

theorem mpc_total_stage_le_initial_val {val stage : Nat → Int}
    (hcert : MPCLyapunovCert val stage) (n : Nat) :
    mpcStageSum stage n ≤ val 0 := by
  have hcum := mpc_cumulative_cost_bound hcert n
  have hvn := hcert.val_nonneg n
  omega

theorem mpc_val_monotone_step {val stage : Nat → Int}
    (hcert : MPCLyapunovCert val stage) (k : Nat) :
    val (k + 1) ≤ val k := by
  have hd := hcert.descent k
  have hs := hcert.stage_nonneg k
  omega

theorem mpc_val_le_initial {val stage : Nat → Int}
    (hcert : MPCLyapunovCert val stage) (n : Nat) :
    val n ≤ val 0 := by
  have hcum := mpc_cumulative_cost_bound hcert n
  have hsn := mpc_stage_sum_nonneg hcert.stage_nonneg n
  omega

theorem mpc_single_step_stage_le_initial {val stage : Nat → Int}
    (hcert : MPCLyapunovCert val stage) (k : Nat) :
    stage k ≤ val 0 := by
  have htot := mpc_total_stage_le_initial_val hcert (k + 1)
  rw [mpc_stage_sum_succ] at htot
  have hprev := mpc_stage_sum_nonneg hcert.stage_nonneg k
  omega

theorem mpc_cert_add {v1 s1 v2 s2 : Nat → Int}
    (h1 : MPCLyapunovCert v1 s1) (h2 : MPCLyapunovCert v2 s2) :
    MPCLyapunovCert (fun k => v1 k + v2 k) (fun k => s1 k + s2 k) := by
  refine mpc_cert_intro (fun k => ?_) (fun k => ?_) (fun k => ?_)
  · have a := h1.val_nonneg k; have b := h2.val_nonneg k; omega
  · have a := h1.stage_nonneg k; have b := h2.stage_nonneg k; omega
  · have a := h1.descent k; have b := h2.descent k; omega

theorem mpc_cert_scale {c : Int} (hc : 0 ≤ c) {v s : Nat → Int}
    (h : MPCLyapunovCert v s) :
    MPCLyapunovCert (fun k => c * v k) (fun k => c * s k) := by
  refine mpc_cert_intro (fun k => Int.mul_nonneg hc (h.val_nonneg k))
    (fun k => Int.mul_nonneg hc (h.stage_nonneg k)) (fun k => ?_)
  have hd := h.descent k
  have hmul : c * (v (k + 1) + s k) ≤ c * v k := Int.mul_le_mul_of_nonneg_left hd hc
  have hexp : c * v (k + 1) + c * s k = c * (v (k + 1) + s k) := by grind
  omega

theorem mpc_cert_zero : MPCLyapunovCert (fun _ => 0) (fun _ => 0) :=
  mpc_cert_intro (fun _ => by omega) (fun _ => by omega) (fun _ => by omega)

/-- Sealed 1D Primal-Dual Lagrangian Saddle-Point Certificate:
    `L(x*, y) ≤ L(x*, y*) ≤ L(x, y*)` for all primal `x` and dual `y`. -/
structure SaddlePoint1D (lagr : Int → Int → Int) (xStar yStar : Int) : Prop where
  private mk ::
  dual_max : ∀ y : Int, lagr xStar y ≤ lagr xStar yStar
  primal_min : ∀ x : Int, lagr xStar yStar ≤ lagr x yStar

theorem saddle_point1d_intro {lagr : Int → Int → Int} {xs ys : Int}
    (hd : ∀ y : Int, lagr xs y ≤ lagr xs ys)
    (hp : ∀ x : Int, lagr xs ys ≤ lagr x ys) :
    SaddlePoint1D lagr xs ys :=
  ⟨hd, hp⟩

theorem saddle_point1d_dual_le {lagr : Int → Int → Int} {xs ys : Int}
    (h : SaddlePoint1D lagr xs ys) (y : Int) :
    lagr xs y ≤ lagr xs ys := h.dual_max y

theorem saddle_point1d_primal_ge {lagr : Int → Int → Int} {xs ys : Int}
    (h : SaddlePoint1D lagr xs ys) (x : Int) :
    lagr xs ys ≤ lagr x ys := h.primal_min x

/-- Primal-Dual Saddle-Point Weak Duality Bounding Theorem:
    at any saddle point `(x*, y*)`, every dual evaluation `L(x*, y)` is bounded above by every primal evaluation `L(x, y*)`! -/
theorem saddle_weak_duality {lagr : Int → Int → Int} {xs ys : Int}
    (hs : SaddlePoint1D lagr xs ys) (x y : Int) :
    lagr xs y ≤ lagr x ys := by
  have hd := hs.dual_max y
  have hp := hs.primal_min x
  omega

theorem saddle_duality_gap_nonneg {lagr : Int → Int → Int} {xs ys : Int}
    (hs : SaddlePoint1D lagr xs ys) (x y : Int) :
    0 ≤ lagr x ys - lagr xs y := by
  have hw := saddle_weak_duality hs x y
  omega

theorem saddle_two_values_eq {lagr : Int → Int → Int} {x1 y1 x2 y2 : Int}
    (h1 : SaddlePoint1D lagr x1 y1) (h2 : SaddlePoint1D lagr x2 y2) :
    lagr x1 y1 = lagr x2 y2 := by
  have a : lagr x1 y2 ≤ lagr x1 y1 := h1.dual_max y2
  have b : lagr x2 y2 ≤ lagr x1 y2 := h2.primal_min x1
  have c : lagr x2 y1 ≤ lagr x2 y2 := h2.dual_max y1
  have d : lagr x1 y1 ≤ lagr x2 y1 := h1.primal_min x2
  omega

theorem fenchel_quad_gap_zero_origin (a b c : Int) :
    fenchelQuadGap a b c 0 0 = 0 := by
  rw [fenchel_quad_gap_def]
  omega

theorem fenchel_quad_gap_diag (a x y : Int) :
    fenchelQuadGap a a a x y = a * ((x - y) * (x - y)) := by
  rw [fenchel_quad_gap_def]
  grind

theorem fenchel_quad_gap_neg_both (a b c x y : Int) :
    fenchelQuadGap a b c (-x) (-y) = fenchelQuadGap a b c x y := by
  rw [fenchel_quad_gap_def, fenchel_quad_gap_def]
  grind

theorem fenchel_quad_gap_complete_sq (a b c x y : Int) :
    a * fenchelQuadGap a b c x y =
      (a * x - c * y) * (a * x - c * y) + (a * b - c * c) * (y * y) := by
  rw [fenchel_quad_gap_def]
  grind

/-- Positive-Semidefinite Bilinear / Fenchel-Young Quadratic Duality Theorem (Gold Pillar `3/3`):
    whenever `0 ≤ a`, `0 ≤ b`, and `c^2 ≤ a * b`, `0 ≤ a * x^2 + b * y^2 - 2 c x y` for ALL `x, y : Int`! -/
theorem fenchel_quad_gap_nonneg {a b c : Int}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hdisc : c * c ≤ a * b) (x y : Int) :
    0 ≤ fenchelQuadGap a b c x y := by
  by_cases haz : a = 0
  · subst haz
    have hc0 : c = 0 := by
      have hsq : 0 ≤ c * c := int_sq_nonneg c
      have hcz : c * c = 0 := by omega
      rcases Int.mul_eq_zero.mp hcz with h | h <;> exact h
    subst hc0
    rw [fenchel_quad_gap_def]
    have hby : 0 ≤ b * (y * y) := Int.mul_nonneg hb (int_sq_nonneg y)
    omega
  · have hapos : 0 < a := by omega
    have hid := fenchel_quad_gap_complete_sq a b c x y
    have t1 : 0 ≤ (a * x - c * y) * (a * x - c * y) := int_sq_nonneg (a * x - c * y)
    have t2 : 0 ≤ (a * b - c * c) * (y * y) := Int.mul_nonneg (by omega) (int_sq_nonneg y)
    have hprod : 0 ≤ a * fenchelQuadGap a b c x y := by omega
    by_cases hneg : fenchelQuadGap a b c x y < 0
    · have hlt : a * fenchelQuadGap a b c x y < a * 0 := Int.mul_lt_mul_of_pos_left hneg hapos
      omega
    · omega

theorem fenchel_quad_young_bound {a b c : Int}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hdisc : c * c ≤ a * b) (x y : Int) :
    2 * c * (x * y) ≤ a * (x * x) + b * (y * y) := by
  have hg := fenchel_quad_gap_nonneg ha hb hdisc x y
  rw [fenchel_quad_gap_def] at hg
  omega

end Tengai.Bounds
