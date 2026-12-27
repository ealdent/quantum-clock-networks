import Formal.ClockMonitorOptimum

/-!
Apply the bound directly to the two clock banks and
compute the six-tick scores and saturation costs.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Monitor
open Readout Resonance Register Offset Universal

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Witness
variable (d2 : 2 ≤ d) (b : ℝ) (z : 0 ≤ b) (see : Bool)
variable {H : Operator X} {δ : ℝ} (P : Pair H δ) (s : SymmetricOp H)
variable (R : Operator Y) (y : SymmetricOp R) (a : ℝ) (u : a ≠ 0)
variable (r : Y → ℂ) (h : weight r = 1)
include d2 z h in
theorem physical :
    let M := model d P s R y a u
    IsGreatest {p | ∃ N, protectedAll M N b see ∧ score M N r = p} (limit d b see) :=
  best d2 b z see _ (independentOp (copies H (Slots d))) rfl r h

include d2 in
theorem ceiling :
    limit d b see = 1/(d:ℝ) + room d / 5 ↔ factor see d ≤ b := by
  have j := room_pos d2
  rw [limit,add_right_inj,div_left_inj' (show (5:ℝ) ≠ 0 by norm_num),min_eq_left_iff]
  cases see
  · change room d ≤ room d*b ↔ 1 ≤ b
    exact (le_mul_iff_one_le_right j)
  rfl

theorem six_pointer : limit 6 0.1 false = 11/60 := by norm_num [limit,room]
theorem six_flag : limit 6 0.1 true = 14/75 := by norm_num [limit,room]
theorem six_gap : limit 6 0.1 true - limit 6 0.1 false = 1/300 := by
  rw [six_pointer,six_flag]
  norm_num
theorem six_ceiling : limit 6 b see = 1/3 ↔ (if see then 5/6 else 1) ≤ b := by
  have t := ceiling (d:=6) (by decide) b see
  norm_num [room,factor] at t
  exact t

end ClockNetwork.Monitor
