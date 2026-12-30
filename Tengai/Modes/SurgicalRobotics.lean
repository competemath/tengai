import Tengai.Geometry.Vec3
import Tengai.Geometry.RotationsSO3
import Tengai.Geometry.RigidSE3
import Tengai.Robotics.SurgicalRCM
import Tengai.Robotics.DexterousTooling
import Tengai.Robotics.ControlBarrier
import Tengai.Robotics.KinematicsPassivity
import Tengai.Negative.GeometryConvexSharpness
import Tengai.Negative.ControlSharpness
import Tengai.Negative.RoboticsSharpness

/-!
# Tengai.Modes.SurgicalRobotics

Blazing-fast isolated Surgical & Kinematic Robotics mode (`SO(3)`/`SE(3)` 3D geometry, trocar RCM
safety, arterial separating-plane keep-out, antagonistic tendon-driven wrists, dual-trocar skew-shaft
collision avoidance, anisotropic tissue palpation compliance, discrete CBFs, Routh-Hurwitz stability,
and bilateral teleoperation passivity, plus domain-scoped counterexamples).
Never loads `Tengai.Physics.*` or pure number-theory/graph modules.
-/
