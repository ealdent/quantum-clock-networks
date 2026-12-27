import Formal.ClockLampMirrorClock
import Formal.ClockLampReturnAdaptive

/-!
Each query chooses either preparation column and any
real delay. Every branch uses fresh independent data.
Internal coins and unfinished branches are allowed.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampTrials
open Readout Resonance Register Offset Apparatus Grouped

open LampReturn LampMirror
variable {a h ε : ℝ} {α β : ℂ} {Y Z : Type}
open LampDirection
variable {x y : Bool → ℝ → ℝ} {P : LampMirror.Task Y}

abbrev Table := Bool → ℝ → ℝ
def Valid (x : Table) := ∀ c s, x c s ∈ Set.Icc (0:ℝ) 1

theorem valid (C : Calibrated α β a) (t : ℝ) (f b : Bool) :
    Valid (column α β a t f b) := by
  intro c s
  unfold column
  split
  · exact ⟨Complex.normSq_nonneg _,LampReturn.at_most C.mass (map_one _) (map_one _)⟩
  exact ⟨Complex.normSq_nonneg _,LampReturn.at_most C.mass C.first C.second⟩

inductive Trial (Y : Type) where
  | wait
  | report (answer : Y)
  | ask (c : Bool) (s : ℝ) (yes no : Trial Y)
  | coin (p : ℝ) (h : p ∈ Set.Icc (0:ℝ) 1) (yes no : Trial Y)

namespace Trial

def calls : Trial Y → ℕ
  | wait | report _ => 0
  | ask _ _ u v => max u.calls v.calls + 1
  | coin _ _ u v => max u.calls v.calls

def hit (x : Table) (r : Y) : Trial Y → ℝ
  | wait => 0
  | report y => if y = r then 1 else 0
  | ask c s u v => x c s * u.hit x r + (1 - x c s) * v.hit x r
  | coin p _ u v => p * u.hit x r + (1 - p) * v.hit x r

theorem blend {p u v : ℝ} (g : p ∈ Set.Icc (0:ℝ) 1)
    (h : u ∈ Set.Icc (0:ℝ) 1) (k : v ∈ Set.Icc (0:ℝ) 1) :
    p*u + (1-p)*v ∈ Set.Icc (0:ℝ) 1 := by
  have z := sub_nonneg.mpr g.2
  exact ⟨add_nonneg (mul_nonneg g.1 h.1) (mul_nonneg z k.1),
    (add_le_add (mul_le_mul_of_nonneg_left h.2 g.1)
      (mul_le_mul_of_nonneg_left k.2 z)).trans_eq (by ring)⟩

theorem bounds (D : Trial Y) (g : Valid x) (r : Y) : D.hit x r ∈ Set.Icc (0:ℝ) 1 := by
  induction D with
  | wait => simp [hit]
  | report y => by_cases p : y = r <;> simp [hit,p]
  | ask c s _ _ h k => exact blend (g c s) h k
  | coin _ p _ _ h k => exact blend p h k

end Trial

end ClockNetwork.LampTrials
