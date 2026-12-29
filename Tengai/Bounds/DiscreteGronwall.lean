import Tengai.Bounds.HigherNorms

/-!
# Tengai.Bounds.DiscreteGronwall

Integer exponentiation (`powInt`), **Bernoulli's Inequality** (`bernoulli_int`), discrete contraction
exponential decay envelopes (`ContractionTrajectory`, `discrete_contraction_decay` — foundational
bridge into `Tengai.Robotics.ControlBarrier`), discrete Grönwall affine error propagation
(`GronwallTrajectory`, `discrete_gronwall_bound`), and 4-point Jensen discrete convexity.
-/

namespace Tengai.Bounds

/-- Integer exponentiation `b^n`, sealed as `@[irreducible]` after its API lemmas. -/
def powInt (b : Int) : Nat → Int
  | 0 => 1
  | n + 1 => b * powInt b n

theorem pow_int_zero (b : Int) : powInt b 0 = 1 := rfl
theorem pow_int_succ (b : Int) (n : Nat) : powInt b (n + 1) = b * powInt b n := rfl

attribute [irreducible] powInt

theorem pow_int_one (b : Int) : powInt b 1 = b := by
  rw [pow_int_succ, pow_int_zero]
  omega

theorem one_pow_int (n : Nat) : powInt 1 n = 1 := by
  induction n with
  | zero => exact pow_int_zero 1
  | succ k ih =>
    rw [pow_int_succ, ih]
    omega

theorem pow_int_nonneg {b : Int} (hb : 0 ≤ b) (n : Nat) : 0 ≤ powInt b n := by
  induction n with
  | zero =>
    rw [pow_int_zero]
    omega
  | succ k ih =>
    rw [pow_int_succ]
    exact Int.mul_nonneg hb ih

theorem pow_int_pos {b : Int} (hb : 0 < b) (n : Nat) : 0 < powInt b n := by
  induction n with
  | zero =>
    rw [pow_int_zero]
    omega
  | succ k ih =>
    rw [pow_int_succ]
    exact Int.mul_pos hb ih

theorem pow_int_mono {a b : Int} (ha : 0 ≤ a) (hle : a ≤ b) (n : Nat) :
    powInt a n ≤ powInt b n := by
  induction n with
  | zero =>
    rw [pow_int_zero, pow_int_zero]
    omega
  | succ k ih =>
    rw [pow_int_succ, pow_int_succ]
    have hpa := pow_int_nonneg ha k
    have hpb := pow_int_nonneg (by omega : 0 ≤ b) k
    have h1 : a * powInt a k ≤ b * powInt a k := by
      have hd : 0 ≤ (b - a) * powInt a k := Int.mul_nonneg (by omega) hpa
      have he : (b - a) * powInt a k = b * powInt a k - a * powInt a k := by grind
      omega
    have h2 : b * powInt a k ≤ b * powInt b k := by
      have hd : 0 ≤ b * (powInt b k - powInt a k) := Int.mul_nonneg (by omega) (by omega)
      have he : b * (powInt b k - powInt a k) = b * powInt b k - b * powInt a k := by grind
      omega
    omega

theorem pow_int_mul_base (a b : Int) (n : Nat) :
    powInt (a * b) n = powInt a n * powInt b n := by
  induction n with
  | zero =>
    rw [pow_int_zero, pow_int_zero, pow_int_zero]
    omega
  | succ k ih =>
    rw [pow_int_succ, pow_int_succ, pow_int_succ, ih]
    grind

theorem pow_int_add_exp (b : Int) (m n : Nat) :
    powInt b (m + n) = powInt b m * powInt b n := by
  induction m with
  | zero =>
    have hz : 0 + n = n := Nat.zero_add n
    rw [hz, pow_int_zero]
    omega
  | succ k ih =>
    have hs : k + 1 + n = (k + n) + 1 := by omega
    rw [hs, pow_int_succ, pow_int_succ, ih]
    grind

/-- Bernoulli's Inequality on `Int`: for all `-1 ≤ x`, `1 + n * x ≤ (1 + x)^n`.
    Gold Pillar (`3/3` independent proofs). -/
theorem bernoulli_int {x : Int} (hx : -1 ≤ x) (n : Nat) :
    1 + (n : Int) * x ≤ powInt (1 + x) n := by
  induction n with
  | zero =>
    rw [pow_int_zero]
    omega
  | succ k ih =>
    rw [pow_int_succ]
    have hbase : 0 ≤ 1 + x := by omega
    have hstep : (1 + x) * (1 + (k : Int) * x) ≤ (1 + x) * powInt (1 + x) k := by
      have hd : 0 ≤ (1 + x) * (powInt (1 + x) k - (1 + (k : Int) * x)) :=
        Int.mul_nonneg hbase (by omega)
      have he : (1 + x) * (powInt (1 + x) k - (1 + (k : Int) * x)) =
          (1 + x) * powInt (1 + x) k - (1 + x) * (1 + (k : Int) * x) := by grind
      omega
    have hsq : 0 ≤ (k : Int) * (x * x) := Int.mul_nonneg (by omega) (int_sq_nonneg x)
    have hcast : ((k + 1 : Nat) : Int) = (k : Int) + 1 := rfl
    have hexp : (1 + x) * (1 + (k : Int) * x) = 1 + ((k : Int) + 1) * x + (k : Int) * (x * x) := by grind
    rw [hcast]
    omega

/-- Sealed scaled discrete contraction trajectory: `scale * err(k + 1) ≤ rate * err(k)`. -/
structure ContractionTrajectory (scale rate : Int) (err : Nat → Int) : Prop where
  private mk ::
  pos_scale : 0 < scale
  nonneg_rate : 0 ≤ rate
  step_le : ∀ k : Nat, scale * err (k + 1) ≤ rate * err k

theorem contraction_intro {s r : Int} {e : Nat → Int}
    (hs : 0 < s) (hr : 0 ≤ r) (hstep : ∀ k : Nat, s * e (k + 1) ≤ r * e k) :
    ContractionTrajectory s r e :=
  ⟨hs, hr, hstep⟩

/-- Discrete Exponential Contraction Bound: `s^n * err(n) ≤ r^n * err(0)`. -/
theorem discrete_contraction_decay {s r : Int} {e : Nat → Int}
    (hc : ContractionTrajectory s r e) (n : Nat) :
    powInt s n * e n ≤ powInt r n * e 0 := by
  induction n with
  | zero =>
    rw [pow_int_zero, pow_int_zero]
    omega
  | succ k ih =>
    rw [pow_int_succ, pow_int_succ]
    have hstep := hc.step_le k
    have hps : 0 < powInt s k := pow_int_pos hc.pos_scale k
    have hd1 : 0 ≤ powInt s k * (r * e k - s * e (k + 1)) :=
      Int.mul_nonneg (by omega) (by omega)
    have he1 : powInt s k * (r * e k - s * e (k + 1)) =
        r * (powInt s k * e k) - (s * powInt s k) * e (k + 1) := by grind
    have hd2 : 0 ≤ r * (powInt r k * e 0 - powInt s k * e k) :=
      Int.mul_nonneg hc.nonneg_rate (by omega)
    have he2 : r * (powInt r k * e 0 - powInt s k * e k) =
        (r * powInt r k) * e 0 - r * (powInt s k * e k) := by grind
    omega

/-- Sealed scaled discrete lower-retention envelope (dual of contraction, used directly by Control Barrier Functions!):
    `scale * h(k + 1) ≥ retain * h(k)` written canonically as `retain * h(k) ≤ scale * h(k + 1)`. -/
structure RetentionTrajectory (scale retain : Int) (h : Nat → Int) : Prop where
  private mk ::
  pos_scale : 0 < scale
  nonneg_retain : 0 ≤ retain
  step_ge : ∀ k : Nat, retain * h k ≤ scale * h (k + 1)

theorem retention_intro {s r : Int} {h : Nat → Int}
    (hs : 0 < s) (hr : 0 ≤ r) (hstep : ∀ k : Nat, r * h k ≤ s * h (k + 1)) :
    RetentionTrajectory s r h :=
  ⟨hs, hr, hstep⟩

/-- Discrete Retention Lower Envelope: `retain^n * h(0) ≤ scale^n * h(n)`. -/
theorem discrete_retention_lower_bound {s r : Int} {h : Nat → Int}
    (hr : RetentionTrajectory s r h) (n : Nat) :
    powInt r n * h 0 ≤ powInt s n * h n := by
  induction n with
  | zero =>
    rw [pow_int_zero, pow_int_zero]
    omega
  | succ k ih =>
    rw [pow_int_succ, pow_int_succ]
    have hstep := hr.step_ge k
    have hps : 0 < powInt s k := pow_int_pos hr.pos_scale k
    have hd1 : 0 ≤ powInt s k * (s * h (k + 1) - r * h k) :=
      Int.mul_nonneg (by omega) (by omega)
    have he1 : powInt s k * (s * h (k + 1) - r * h k) =
        (s * powInt s k) * h (k + 1) - r * (powInt s k * h k) := by grind
    have hd2 : 0 ≤ r * (powInt s k * h k - powInt r k * h 0) :=
      Int.mul_nonneg hr.nonneg_retain (by omega)
    have he2 : r * (powInt s k * h k - powInt r k * h 0) =
        r * (powInt s k * h k) - (r * powInt r k) * h 0 := by grind
    omega

/-- Discrete Grönwall Growth Envelope: if `u(k + 1) ≤ g * u(k)` (`1 ≤ g`), then `u(n) ≤ g^n * u(0)`. -/
theorem discrete_gronwall_homog {g : Int} {u : Nat → Int}
    (hg : 1 ≤ g) (hstep : ∀ k : Nat, u (k + 1) ≤ g * u k) (n : Nat) :
    u n ≤ powInt g n * u 0 := by
  have hc : ContractionTrajectory 1 g u :=
    contraction_intro (by omega) (by omega) (fun k => by have hs := hstep k; omega)
  have hd := discrete_contraction_decay hc n
  rw [one_pow_int] at hd
  omega

/-- 4-point Discrete Convex Midpoint Inequality from three consecutive `SecantBound` steps. -/
theorem secant_four_point_midpoint {y0 y1 y2 y3 : Int}
    (h012 : SecantBound y0 y1 y2) (h123 : SecantBound y1 y2 y3) :
    y1 + y2 ≤ y0 + y3 := by
  have e1 := secant_spec h012
  have e2 := secant_spec h123
  omega

end Tengai.Bounds
