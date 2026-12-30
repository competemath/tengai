import Tengai.Geometry.Vec3
import Tengai.Geometry.RotationsSO3
import Tengai.Geometry.RigidSE3
import Tengai.Physics.Mechanics
import Tengai.Physics.Symplectic
import Tengai.Physics.Relativity
import Tengai.Physics.ElectromagnetismWaves
import Tengai.Physics.QuantumThermodynamics
import Tengai.Negative.GeometryConvexSharpness
import Tengai.Negative.PhysicsSharpness

/-!
# Tengai.Modes.Physics

Blazing-fast isolated Physics mode (central-force & rigid-body mechanics, Symplectic Leapfrog shadow
Hamiltonians, 4D Minkowski Special Relativity, Maxwell electromagnetic Poynting bounds, 2-level Bloch
qubit & Robertson-Schrödinger uncertainty, and discrete detailed-balance Second-Law thermodynamics,
plus domain-scoped counterexamples).
Never loads `Tengai.Robotics.*` or pure number-theory/graph modules.
-/
