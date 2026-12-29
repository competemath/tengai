import Tengai.Arithmetic.Parity
import Tengai.Arithmetic.Divisibility
import Tengai.Arithmetic.Primes
import Tengai.Arithmetic.Modular
import Tengai.Combinatorics.Sums
import Tengai.Combinatorics.Fibonacci
import Tengai.Combinatorics.Counting
import Tengai.Combinatorics.Binomial
import Tengai.Combinatorics.Graphs
import Tengai.Algebra.Gaussian
import Tengai.Algebra.Pell
import Tengai.Algebra.Quaternions
import Tengai.Algebra.Matrices2
import Tengai.Bounds.Inequalities
import Tengai.Bounds.HigherNorms
import Tengai.Bounds.DiscreteGronwall
import Tengai.Bounds.ConvexOptimization
import Tengai.Geometry.Vec3
import Tengai.Geometry.RotationsSO3
import Tengai.Geometry.RigidSE3
import Tengai.Robotics.SurgicalRCM
import Tengai.Robotics.ControlBarrier
import Tengai.Robotics.KinematicsPassivity
import Tengai.Physics.Mechanics
import Tengai.Physics.Symplectic
import Tengai.Physics.Relativity
import Tengai.Physics.ElectromagnetismWaves
import Tengai.Negative.Sharpness
import Tengai.Negative.SpecialistSharpness

/-!
# Tengai

The clean, canonical, zero-dependency (`Init`-only) AI-first mathematical & specialist verification core:
- **Foundational Mature Cones**: `Arithmetic`, `Combinatorics`, `Algebra` (Gaussian, Pell, Quaternions, `SL(2,ℤ)`),
  and `Bounds` (3D/4D Cauchy-Schwarz, Chebyshev, Rearrangement, Bernoulli, Discrete Grönwall).
- **Specialist Heavyweight Cones**:
  - `Geometry`: 3D Lie/vector algebra, skew-symmetric `so(3)` hat isomorphism, scaled `SO(3)` & Euler-Rodrigues
    unit-quaternion homomorphism, and `SE(3)` rigid motions / spatial twists & wrenches.
  - `Robotics`: Minimally-invasive surgical Remote Center of Motion (trocar RCM safety, linear separating-plane
    anatomical vessel keep-out certificates, Yoshikawa wrist manipulability & gimbal-lock detection),
    Discrete-Time Control Barrier Functions (`DiscreteCBF`), Lyapunov finite-time settling, Routh-Hurwitz
    stability, and bilateral surgical teleoperation passivity.
  - `Physics`: Newtonian/Noether central-force angular momentum conservation, Koenig & Steiner parallel-axis
    rotational mechanics, Symplectic Leapfrog / Störmer-Verlet exact shadow-Hamiltonian conservation vs Explicit
    Euler energy blowup, and 4D Minkowski Special Relativity / subluminal Lorentz boost group invariance.
- **First-Class Negative Math (`Tengai.Negative`)**: verified sharpness & domain counterexamples invoked
  post-failure by `by tengai` and immediately by `#tengai_disprove`.

Alternate independent Tawatur routes live in `tawatur/<id>/` (compiled and verified in CI, never imported here
so `import Tengai` stays instant).
-/
