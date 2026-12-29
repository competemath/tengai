import Tengai.Algebra.Matrices2
import Tengai.Bounds.Inequalities
import Tengai.Bounds.HigherNorms
import Tengai.Bounds.DiscreteGronwall
import Tengai.Bounds.ConvexOptimization
import Tengai.Bounds.KalmanMPC
import Tengai.Robotics.ControlBarrier
import Tengai.Robotics.KinematicsPassivity
import Tengai.Negative.GeometryConvexSharpness
import Tengai.Negative.ControlSharpness

/-!
# Tengai.Modes.ControlOptimization

Blazing-fast isolated Control, Estimation & Convex Optimization mode (Bregman/Moreau/Huber proximal
operators, Joseph-form discrete Kalman filtering, receding-horizon MPC terminal Lyapunov certificates,
primal-dual saddle-point duality, discrete CBFs, Routh-Hurwitz stability, and passivity).
Never loads `Tengai.Physics.*` or pure number-theory/graph modules.
-/
