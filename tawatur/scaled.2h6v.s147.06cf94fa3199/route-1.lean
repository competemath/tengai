import Tengai.Physics.Relativity

namespace Tawatur.LorentzComposeViaUnitTimeEvent

open Tengai.Physics

def unitClock : Event4 := ⟨1, 0, 0, 0⟩

theorem composed_hyperbola_from_clock {g1 bg1 s1 g2 bg2 s2 : Int}
    (h1 : ScaledLorentzParams g1 bg1 s1) (h2 : ScaledLorentzParams g2 bg2 s2) :
    (g1 * g2 + bg1 * bg2) * (g1 * g2 + bg1 * bg2) -
      (g1 * bg2 + bg1 * g2) * (g1 * bg2 + bg1 * g2) =
      (s1 * s2) * (s1 * s2) := by
  have hi1 := lorentz_boost_preserves_interval h1 (lorentzBoostX g2 bg2 s2 unitClock)
  have hi2 := lorentz_boost_preserves_interval h2 unitClock
  rw [hi2, lorentz_boost_compose_action] at hi1
  dsimp [unitClock] at hi1
  rw [lorentz_boost_x_def, minkowski_sq_def, minkowski_sq_def] at hi1
  dsimp only at hi1
  grind

theorem composed_gamma_pos_from_timelike {g1 bg1 s1 g2 bg2 s2 : Int}
    (h1 : ScaledLorentzParams g1 bg1 s1) (h2 : ScaledLorentzParams g2 bg2 s2) :
    0 < g1 * g2 + bg1 * bg2 := by
  have sb1 := lorentz_subluminal_bound h1
  have sb2 := lorentz_subluminal_bound h2
  if hbg : 0 ≤ bg1 * bg2 then
    have hp := Int.mul_pos h1.pos_gamma h2.pos_gamma
    omega
  else
    have hdiff : 0 < (g1 + bg1) * (g2 + bg2) + (g1 - bg1) * (g2 - bg2) := by
      have p1 : 0 < (g1 + bg1) * (g2 + bg2) := Int.mul_pos (by omega) (by omega)
      have p2 : 0 < (g1 - bg1) * (g2 - bg2) := Int.mul_pos (by omega) (by omega)
      omega
    have hex : (g1 + bg1) * (g2 + bg2) + (g1 - bg1) * (g2 - bg2) =
        2 * (g1 * g2 + bg1 * bg2) := by grind
    omega

theorem lorentz_boost_compose_params {g1 bg1 s1 g2 bg2 s2 : Int}
    (h1 : ScaledLorentzParams g1 bg1 s1) (h2 : ScaledLorentzParams g2 bg2 s2) :
    ScaledLorentzParams (g1 * g2 + bg1 * bg2) (g1 * bg2 + bg1 * g2) (s1 * s2) :=
  lorentz_params_intro
    (Int.mul_pos h1.pos_scale h2.pos_scale)
    (composed_gamma_pos_from_timelike h1 h2)
    (composed_hyperbola_from_clock h1 h2)

end Tawatur.LorentzComposeViaUnitTimeEvent
