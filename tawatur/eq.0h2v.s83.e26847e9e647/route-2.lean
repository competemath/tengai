import Tengai.Combinatorics.Binomial
import Tengai.Robotics.KinematicsPassivity

namespace Tawatur.HockeyStickPortSumInt

open Tengai.Combinatorics
open Tengai.Robotics

def diagSeqInt (r : Nat) (i : Nat) : Int :=
  (choose (r + i + 1) (r + 1) : Int)

theorem diag_seq_diff_int (r i : Nat) :
    diagSeqInt r (i + 1) - diagSeqInt r i = (choose (r + i + 1) r : Int) := by
  dsimp [diagSeqInt]
  have hs : r + (i + 1) + 1 = (r + i + 1) + 1 := by omega
  rw [hs, choose_succ_succ (r + i + 1) r]
  omega

theorem diag_sum_int_eq_port (r n : Nat) :
    (diagChooseSum r n : Int) =
      diagSeqInt r 0 + portSum (fun i => diagSeqInt r (i + 1) - diagSeqInt r i) n := by
  induction n with
  | zero =>
    rw [diag_choose_sum_zero, port_sum_zero]
    dsimp [diagSeqInt]
    have hz : r + 0 + 1 = r + 1 := by omega
    rw [hz, choose_self r, choose_self (r + 1)]
    omega
  | succ k ih =>
    rw [diag_choose_sum_succ, port_sum_succ, diag_seq_diff_int]
    have hcast : ((diagChooseSum r k + choose (r + k + 1) r : Nat) : Int) =
        (diagChooseSum r k : Int) + (choose (r + k + 1) r : Int) := rfl
    rw [hcast, ih]
    omega

theorem int_cast_inj {a b : Nat} (h : (a : Int) = (b : Int)) : a = b := by
  omega

theorem hockey_stick_choose (r n : Nat) :
    diagChooseSum r n = choose (r + n + 1) (r + 1) := by
  apply int_cast_inj
  rw [diag_sum_int_eq_port r n, port_sum_telescope (diagSeqInt r) n]
  rfl

end Tawatur.HockeyStickPortSumInt
