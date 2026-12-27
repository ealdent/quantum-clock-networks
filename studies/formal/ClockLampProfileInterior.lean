import Formal.ClockLampProfileAllowed

/-!
An exact converse for the strict interior. Only the total
variation can restrict these finite sequences of signed signals
away from the endpoint. The full observation can simultaneously
be as informative as desired below its own optimum.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampProfile
open Readout Resonance Register Offset Apparatus Grouped

open LampOrder LampOrbit LampLimit LampCut FiniteDial Spectrum Storage
variable {I J A Y : Type} [Fintype I] [Fintype J] [Fintype A] [Fintype Y]
variable {a d z ε : ℝ} {n : ℕ}
open Stationary LampFrame
variable {X : Type} [Fintype X] {F K P : Operator X} {b : ℝ}
variable (B : Bands K levels) (W : HiddenBit.Twins F K P b)
variable (R : Rule levels a A)

variable (f : SymmetricOp F) (s : SymmetricOp K) (c : Commute F K) (p : Sharp P)
variable {u : ℝ}
include f s c p

theorem large (H : IsLUB (unrestricted B W a) (1/2+u)) {q : ℝ} (h : q < u) :
    ∃ (A : Type) (_ : Fintype A) (R : Rule levels a A),
      q < amount (LampCut.delta B W R) := by
  by_contra! r
  have l : 1/2+u ≤ 1/2+q := by
    apply H.2
    rintro x ⟨A,i,R,j⟩
    apply ((LampCut.full B W s p f c R).2 j).trans
    rw [LampProfile.score]
    exact add_le_add le_rfl (r A i R)
  linarith

theorem interior (H : IsLUB (unrestricted B W a) (1/2+u)) (h : a ≠ 0) (z : ℝ) (m : 0 ≤ d)
    {v : Fin (n+1) → ℝ} (g : ∑ j, v j = 0) (l : amount v < u) {q : ℝ} (e : q < u) :
    Has B W a z d q v := by
  obtain ⟨A,y,R,k⟩ := large B W f s c p H (max_lt e l)
  obtain ⟨Y,j,D,t,x,r,w⟩ := deliver B W R s p h z m g (le_max_right ..) k
  obtain ⟨C,i,T,o,g',b',z',u',n'⟩ := thin B W D s x m
  exact ⟨C,i,T,o,g',b',z',u'.trans r,(le_max_left _ _).trans_lt (w.trans_le n')⟩

end ClockNetwork.LampProfile
