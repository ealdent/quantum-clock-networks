import Formal.ClockLampCutValue

/-!
For the same hidden pair, even with a prescribed margin and
either fixed decoding convention, the four reported outcomes
have the same least upper bound as full time and lamp records.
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

def attainable (a z d : ℝ) (early : Bool) : Set ℝ :=
  {x | ∃ (A : Type) (_ : Fintype A) (R : Rule levels a A) (θ : ℝ),
    Small R z ∧ Margin R θ z d ∧ ∃ T, Delivers R B F P b θ T ∧
      LampCut.decoded early T (mark B W.u) (mark B W.v) = x}

variable (f : SymmetricOp F) (s : SymmetricOp K) (c : Commute F K) (p : Sharp P)
include f s c p

theorem same (h : a ≠ 0) (z : ℝ) (m : 0 ≤ d) (early : Bool) :
    upperBounds (attainable B W a z d early) = upperBounds (unrestricted B W a) := by
  ext x
  constructor
  · rintro v r ⟨A,i,R,g⟩
    by_contra! w
    obtain ⟨Y,y,D,θ,j,l⟩ := near B W s p R h early z m (sub_pos.mpr w)
    obtain ⟨J,r',U,g',k,q⟩ := LampCut.compress B W D early j
    obtain ⟨T,t⟩ := reader B f s c p U θ b
    have u : accuracy B W U early θ ≤ x :=
      v ⟨J,r',U,θ,g',k,T,t,fair B W s p U θ early t⟩
    linarith only [u,q,l,(full B W s p f c R).2 g]
  rintro v r ⟨A,i,R,θ,_,_,T,t,rfl⟩
  rw [fair B W s p R θ early t]
  exact (LampCut.upper B W s p R early θ).trans (v ⟨A,i,R,(full B W s p f c R).1⟩)

theorem limit (h : a ≠ 0) (z : ℝ) (m : 0 ≤ d) (early : Bool)
    {x : ℝ} (v : IsLUB (unrestricted B W a) x) :
    IsLUB (attainable B W a z d early) x := by
  change IsLeast (upperBounds _) _
  rw [same B W f s c p h z m]
  exact v

end ClockNetwork.LampCut
