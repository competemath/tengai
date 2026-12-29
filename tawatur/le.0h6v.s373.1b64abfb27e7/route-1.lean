import Tengai.Geometry.Vec3

namespace Tawatur.CS3ViaVec3Cross

open Tengai.Geometry

theorem dot3_pack (a1 a2 a3 b1 b2 b3 : Int) :
    dot3 ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ = a1 * b1 + a2 * b2 + a3 * b3 := by
  rw [dot3_def]

theorem norm3_pack (x1 x2 x3 : Int) :
    normSq3 ⟨x1, x2, x3⟩ = x1 * x1 + x2 * x2 + x3 * x3 := by
  rw [norm_sq3_def]

theorem cauchy_schwarz_three (a1 a2 a3 b1 b2 b3 : Int) :
    (a1 * b1 + a2 * b2 + a3 * b3) * (a1 * b1 + a2 * b2 + a3 * b3) ≤
      (a1 * a1 + a2 * a2 + a3 * a3) * (b1 * b1 + b2 * b2 + b3 * b3) := by
  rw [← dot3_pack, ← norm3_pack a1 a2 a3, ← norm3_pack b1 b2 b3]
  exact cauchy_schwarz_vec3 ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩

end Tawatur.CS3ViaVec3Cross
