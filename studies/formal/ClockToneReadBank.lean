import Formal.ClockToneReadQubit

/-!
The two qubits carry phases t and rt+β. Each query
selects one of two fixed sharp observables. Both act
on the same four-dimensional signal space.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ToneRead
open Readout Resonance Register Offset Apparatus Grouped

open Real DualTone ClockTrials
open scoped ComplexConjugate
variable {x y r β t δ ε : ℝ} {p q n : ℕ} {z : ℂ} {f j : Bool}
variable {w : Index → ℝ}
open Witness Selection Monitor

abbrev Site := Bool × Bool
def source (r β t : ℝ) := Apparatus.product (bit t) (bit (r*t+β))
def projector (j : Bool) : Operator Site :=
  if j then joined 0 yes else joined yes 0

theorem flat (r β t : ℝ) (i : Site) :
    Complex.normSq (source r β t i) = 1/4 := by
  rw [source,Apparatus.product,map_mul,coordinate,coordinate]
  norm_num

theorem source_weight (r β t : ℝ) : weight (source r β t) = 1 := by
  rw [source,mass_product,normalized,normalized,one_mul]

theorem first (w : Site → ℂ) (i : Site) :
    projector false w i = yes (fun b => w (b,i.2)) i.1 := by
  simp [projector,joined]

theorem second (w : Site → ℂ) (i : Site) :
    projector true w i = yes (fun b => w (i.1,b)) i.2 := by
  simp [projector,joined]

theorem project (j : Bool) : Storage.Sharp (projector j) := by
  cases j
  · refine ⟨joined_sym _ _ sharp.herm zero_sym,fun w => ?_⟩
    funext i
    simp only [first,sharp.twice]
  refine ⟨joined_sym _ _ zero_sym sharp.herm,fun w => ?_⟩
  funext i
  simp only [second,sharp.twice]

theorem response (r β t : ℝ) (j : Bool) :
    mean (projector j) (source r β t) = DualTone.pair r β j t := by
  cases j
  · rw [show projector false = joined yes 0 by rfl,source,mean,Universal.tensor_left,
      dot_product,dot_self,normalized,Complex.ofReal_one,mul_one]
    simpa only [DualTone.pair,DualTone.phase,DualTone.speed,Bool.false_eq_true,if_false,
      one_mul,add_zero] using born t
  have e : projector true (source r β t) =
      Apparatus.product (bit t) (yes (bit (r*t+β))) := by
    rw [show projector true = joined 0 yes by rfl,source,Universal.tensor_action]
    funext i
    simp [Apparatus.product]
  rw [mean,e,source,dot_product,dot_self,normalized,Complex.ofReal_one,one_mul]
  exact born (r*t+β)

end ClockNetwork.ToneRead
