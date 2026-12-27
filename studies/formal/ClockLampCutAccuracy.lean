import Formal.ClockLampCutDecision

/-!
At a fixed cut, opposite interpretations give complementary
success probabilities. Each is bounded by the optimum from
the full reading and the lamp.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampCut
open Readout Resonance Register Offset Apparatus Grouped

open LampOrder LampOrbit LampLimit LampDecision FiniteDial Spectrum Storage Onset
variable {A Y : Type} [Fintype A] [Fintype Y] {a d z δ : ℝ}
variable {R : Rule levels a A} {D : Rule levels a (A ⊕ Y)}
open Stationary Reservoir
variable {X : Type} [Fintype X] {F K P : Operator X} {b : ℝ}
variable (B : Bands K levels) (W : HiddenBit.Twins F K P b)

def success (R : Rule levels a A) (g : A → Bool) :=
  rate (R.table b B P W.u) (R.table b B P W.v) g

def optimum (R : Rule levels a A) :=
  LampDecision.value (LampDecision.diff (R.table b B P W.u) (R.table b B P W.v))

def accuracy (R : Rule levels a A) (early : Bool) (θ : ℝ) :=
  success B W R (group R early θ)

variable (s : SymmetricOp K) (p : Sharp P)
include s p

theorem maximize (R : Rule levels a A) :
    ∃ g, success B W R g = optimum B W R :=
  ⟨_,LampCut.best (R.row b B s p W.one) (R.row b B s p W.two)⟩

theorem upper (R : Rule levels a A) (early : Bool) (θ : ℝ) :
    accuracy B W R early θ ≤ optimum B W R :=
  dominates (R.row b B s p W.one) (R.row b B s p W.two) _

theorem full (f : SymmetricOp F) (c : Commute F K) (R : Rule levels a A) :
    IsGreatest (readings R B W) (optimum B W R) := by
  rw [exact_scores R B W f s c p]
  exact LampDecision.lamp R.total (R.row b B s p W.one) (R.row b B s p W.two)

theorem other (R : Rule levels a A) (early : Bool) (θ : ℝ) :
    accuracy B W R early θ + accuracy B W R (!early) θ = 1 := by
  let x := R.table b B P W.u
  let y := R.table b B P W.v
  have h (k : A) : contribution x y (group R (!early) θ) k =
      -contribution x y (group R early θ) k := by
    rw [signed (R.row b B s p W.one) (R.row b B s p W.two),
      signed (R.row b B s p W.one) (R.row b B s p W.two)]
    unfold group policy
    split <;> cases early <;> simp
  change rate x y _ + rate x y _ = _
  simp only [LampCut.formula,h,sum_neg_distrib]
  ring

end ClockNetwork.LampCut
