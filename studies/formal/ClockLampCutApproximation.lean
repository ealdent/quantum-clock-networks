import Formal.ClockLampCutAccuracy

/-!
A new clock implements the optimal binary action at its retained
labels with an arbitrarily small change to the total score. Either
side of the cut may designate the direct action.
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

variable (s : SymmetricOp K) (p : Sharp P)
include s p

theorem preserve (l : Matches R D δ) (c : A ⊕ Y → Bool) (g : A → Bool)
    (m : ∀ i, c (.inl i) = g i) :
    |success B W D c - success B W R g| < δ := by
  obtain ⟨ε,e,b',q⟩ := l
  have t (u : X → ℂ) (y : weight u = 1) :
      |hit (D.table b B P u) c - hit (R.table b B P u) g| ≤ tolerance ε := by
    let M := fun i => choice P (flag (c i))
    have x := uniform (B:=B) (b:=b) q e s M (fun _ => (binary p).1 _) y
    simpa only [LampOrder.probability,hit,Rule.table,M,m] using x
  have j := abs_le.mp (t W.u W.one)
  have k := abs_le.mp (t W.v W.two)
  unfold success rate
  exact abs_lt.mpr ⟨by linarith only [b',j.1,k.2],by linarith only [b',j.2,k.1]⟩

theorem near (R : Rule levels a A) (h : a ≠ 0) (early : Bool) (z : ℝ)
    (m : 0 ≤ d) (v : 0 < δ) :
    ∃ (Y : Type) (_ : Fintype Y) (D : Rule levels a (A ⊕ Y)) (θ : ℝ),
      Margin D θ z d ∧ optimum B W R < accuracy B W D early θ + δ := by
  obtain ⟨g,r⟩ := maximize B W s p R
  obtain ⟨Y,y,D,θ,j,b',k⟩ := assign R h g early z m v
  have w := (abs_lt.mp (preserve B W s p j _ g k)).1
  exact ⟨Y,y,D,θ,b',by rw [← r]; unfold accuracy; linarith⟩

end ClockNetwork.LampCut
