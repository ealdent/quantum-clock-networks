import Formal.ClockToneReadShift

/-!
The yes projector and the relative phase adjustment
combine to give a sharp, invariant joint detector.
The relative adjustment is a unitary on the first half.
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

def detector (r : ℝ) (j : Bool) (s : ℝ) := pullback (twist r s) (test j)

theorem test_sharp (j : Bool) : Storage.Sharp (test j) := by
  refine ⟨(Stationary.lifted_effect encode iso (Storage.yes_effect (project j))).herm,?_⟩
  intro u
  simp only [test,Stationary.lift,LinearMap.comp_apply,Stationary.decode encode iso,
    (project j).twice]

theorem invariant (r : ℝ) (j : Bool) : Commute (totalLaw r) (test j) := by
  apply Stationary.lifted_commutes encode zero_sym (herm r) _ (Commute.zero_left _)
  intro v
  have h := stationary r v
  rw [Eigen] at h
  simp [h]

theorem inverse (r s : ℝ) (w : Joint → ℂ) :
    twist r s (back (twist r s) w) = w := by
  have y : twist r s (twist r (-s) w) = w := by rw [compose,add_neg_cancel,zero]
  conv => lhs;rw [← y]
  rw [Stationary.decode _ (preserves r s),y]

theorem sharp_detector (r : ℝ) (j : Bool) (s : ℝ) :
    Storage.Sharp (detector r j s) := by
  refine ⟨(pulled_effect _ _ (preserves r s) (Storage.yes_effect (test_sharp j))).herm,?_⟩
  intro u
  simp only [detector,pullback,LinearMap.comp_apply,inverse,(test_sharp j).twice]

theorem conserved (r : ℝ) (j : Bool) (s : ℝ) :
    Commute (totalLaw r) (detector r j s) :=
  pulled_commutes _ _ _ _ (herm r) (herm r) (unchanged r s) (invariant r j)

theorem curve (r β t s : ℝ) (j : Bool) :
    mean (detector r j s) (state r β t) = DualTone.pair r β j (t+s) := by
  rw [detector,mean,pull_form,evolves]
  exact (Stationary.lifted_answer encode iso (projector j) (source r β (t+s))).trans
    (response ..)

end ClockNetwork.ToneRead
