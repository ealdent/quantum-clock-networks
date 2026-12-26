import Formal.ClockMonitorBinary

/-!
Use the midpoint before the write and opposite endpoints
after it. For a hidden completion flag the same endpoint
rule is applied at every stage.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Monitor
open Readout Resonance Register Offset Universal

variable {d : ℕ} [NeZero d]

variable (b : ℝ) (z : 0 ≤ b) (see : Bool) (i : ZMod d)
def midway (c : Bool) (j : ZMod d) :=
  if see = true ∧ c = false then (1:ℝ)/2
  else if j = i then (1 + width b see)/2 else (1 - width b see)/2

include z in
theorem width_iv : width b see ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨le_min zero_le_one ?_,min_le_left _ _⟩
  split <;> positivity

omit [NeZero d] in
include z in
theorem midway_iv (c : Bool) (j : ZMod d) :
    midway b see i c j ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨m,n⟩ := width_iv b z see
  rw [midway]
  split_ifs <;> constructor <;> linarith only [m,n]

omit [NeZero d] in
include z in
theorem midway_close : close (midway b see i) b := by
  intro j k
  have h := (width_iv b z see).1
  have g : width b see ≤ if see then 2*b else b := min_le_right _ _
  rw [midway,midway,abs_le]
  cases see <;> simp only [Bool.false_eq_true,Bool.true_eq_false,false_and,
    and_false,and_self,if_true,if_false] at g ⊢ <;>
    split_ifs <;> constructor <;> linarith only [h,g,z]

omit [NeZero d] in
include z in
theorem midway_distance (j : ZMod d) (e : i ≠ j) :
    |midway b see i true i - midway b see i true j| = width b see := by
  simp only [midway,Bool.true_eq_false,and_false,if_false,if_true,Ne.symm e]
  rw [show (1+width b see)/2 - (1-width b see)/2 = width b see by ring,
      abs_of_nonneg (width_iv b z see).1]

end ClockNetwork.Monitor
