import Formal.ClockLampOrbitTransfer

/-!
Take the supremum over actual conserved measurements and
decoders. Even after imposing an arbitrary earlier cutoff and
a fixed finite cap on the number of labels, it is unchanged.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampOrbit
open Readout Resonance Register Offset Apparatus Grouped

open LampLimit LampFrame PhaseCode FiniteDial Spectrum Arithmetic Storage Density
open scoped ComplexConjugate
open Onset Past
variable {X : Type} [Fintype X] {F K P : Operator X} {e a : ℝ}
variable (B : Bands K levels) (W : HiddenBit.Twins F K P e) {α β : ℂ}

def unrestricted (a : ℝ) : Set ℝ :=
  {y | ∃ (A : Type) (_ : Fintype A) (R : Rule levels a A), y ∈ readings R B W}

def before (a z : ℝ) : Set ℝ :=
  {y | ∃ (A : Type) (_ : Fintype A) (R : Rule levels a A), Small R z ∧ y ∈ readings R B W}

theorem sharp (h : a ≠ 0) (o : Setting α β)
    (m : ∀ (A : Type) (_ : Fintype A) (R : Rule levels a A), classified B W α β A R) (z : ℝ) :
    IsLUB (before B W a z) (1/2+LampLimit.ceiling) ∧
    IsLUB (unrestricted B W a) (1/2+LampLimit.ceiling) := by
  have f : before B W a z ⊆ unrestricted B W a := by
    rintro s ⟨A,y,R,_,g⟩
    exact ⟨A,y,R,g⟩
  have c : 1/2+LampLimit.ceiling ∈ upperBounds (unrestricted B W a) := by
    rintro s ⟨A,y,R,g⟩
    exact ((m A y R).1.2 g).trans (m A y R).2.1
  have q : IsLUB (before B W a z) (1/2+LampLimit.ceiling) := by
    refine ⟨fun _ g => c (f g),?_⟩
    intro y b
    by_contra! d
    obtain ⟨L,w,p,_,r,g⟩ := LampFrame.ideal o
    obtain ⟨x,⟨A,k,T,t,rfl⟩,j⟩ := transfer (amplitudes 1 1) (amplitudes α β)
      h (shifted o) z (sub_pos.mpr d) ⟨L,w,p,r,g⟩
    have l : best T α β ≤ y := b ⟨A,k,T,t,(m A k T).1.1⟩
    unfold LampLimit.best at l
    linarith
  exact ⟨q,c,fun _ t => q.2 (fun _ d => t (f d))⟩

end ClockNetwork.LampOrbit
