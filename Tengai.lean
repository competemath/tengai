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
import Tengai.Bounds.KalmanMPC
import Tengai.Geometry.Vec3
import Tengai.Geometry.RotationsSO3
import Tengai.Geometry.RigidSE3
import Tengai.Robotics.SurgicalRCM
import Tengai.Robotics.DexterousTooling
import Tengai.Robotics.ControlBarrier
import Tengai.Robotics.KinematicsPassivity
import Tengai.Physics.Mechanics
import Tengai.Physics.Symplectic
import Tengai.Physics.Relativity
import Tengai.Physics.ElectromagnetismWaves
import Tengai.Physics.QuantumThermodynamics
import Tengai.Negative.Sharpness
import Tengai.Negative.GeometryConvexSharpness
import Tengai.Negative.RoboticsSharpness
import Tengai.Negative.PhysicsSharpness
import Tengai.Negative.SpecialistSharpness
import Tengai.Modes.DiscreteAlgebra
import Tengai.Modes.Core
import Tengai.Modes.SurgicalRobotics
import Tengai.Modes.Physics
import Tengai.Modes.ControlOptimization
import Tengai.Modes.Full

/-!
# Tengai

The canonical, zero-dependency (`Init`-only) AI-first mathematical & specialist verification library.

For blazing-fast domain-isolated sessions that never load sibling specialisms into RAM or proof search,
import a dedicated Mode instead of the full omnibus `Tengai` umbrella:
- `import Tengai.Modes.SurgicalRobotics` (3D `SO(3)`/`SE(3)` + Trocar RCM + Tendon Wrists + Skew-Shaft Collision + Tissue Palpation + CBF/Passivity; zero Physics)
- `import Tengai.Modes.Physics` (Mechanics + Symplectic Leapfrog + Minkowski Relativity + Maxwell Poynting + Quantum Bloch/Thermodynamics; zero Robotics)
- `import Tengai.Modes.ControlOptimization` (Bregman/Moreau/Huber + Joseph Kalman Filter + Receding-Horizon MPC + Saddle Duality + CBF/Hurwitz/Passivity; zero Physics)
- `import Tengai.Modes.DiscreteAlgebra` (Primes/Modular + Combinatorics/Graphs + Gaussian/Pell/Quaternions/`SL(2,ℤ)`; zero Geometry/Robotics/Physics)
- `import Tengai.Modes.Core` (`DiscreteAlgebra` + `Bounds.Inequalities` + `Bounds.HigherNorms`)

Any Mode can also mount deliberate `Tengoku` general-math `.olean` slices (`import TengaiData.Topic.<Slice>`)
via `tools/tengai_mode.py` with zero namespace collisions and full `TengaiSolver` (`by tengai`) integration.
-/
