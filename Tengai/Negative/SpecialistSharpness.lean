import Tengai.Negative.Sharpness
import Tengai.Negative.GeometryConvexSharpness
import Tengai.Negative.ControlSharpness
import Tengai.Negative.RoboticsSharpness
import Tengai.Negative.PhysicsSharpness

/-!
# Tengai.Negative.SpecialistSharpness

Omnibus counterexample umbrella re-exporting `Sharpness`, `GeometryConvexSharpness`,
`RoboticsSharpness`, and `PhysicsSharpness` when the full `Tengai` library is imported.
Individual modes (`Tengai.Modes.SurgicalRobotics`, `Tengai.Modes.Physics`,
`Tengai.Modes.ControlOptimization`, `Tengai.Modes.DiscreteAlgebra`, `Tengai.Modes.Core`)
import only their own domain's counterexample modules so sibling specialisms never load.
-/
