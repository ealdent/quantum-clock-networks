import Formal.ClockLampOrderReplay

/-!
The two joint distributions are produced by separately
conserved measurements. Compare all events on the common
outcome space, embedding the old labels into the enlarged set.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampOrder
open Readout Resonance Register Offset Apparatus Grouped

open LampLimit LampFrame PhaseCode FiniteDial Spectrum Arithmetic Storage Density
open scoped ComplexConjugate
open Onset Past LampOrbit Stationary Reservoir
variable {A Y : Type} [Fintype A] [Fintype Y] {a ε : ℝ}
variable {D : Rule levels a (A ⊕ Y)} {p : Pattern A (Fin 28)}
variable {X L : Type} [Fintype X] [Fintype L] {F K : Operator X} {u : X → ℂ}
variable {R : Rule levels a A} {B : Bands K levels} {b f : ℝ}

def Reads (R : Rule levels a A) (F : Operator X) (B : Bands K levels)
    (b : ℝ) (M : L → Operator X) (T : A × L → Operator (X × Fin 28)) :=
  POVM T ∧ (∀ i, Commute (Stationary.joint F K levels a) (T i)) ∧ Reports R F B b M T

theorem physical {δ : ℝ} (q : Matches R D δ) (B : Bands K levels) (b : ℝ)
    (v : SymmetricOp F) (s : SymmetricOp K) (c : Commute F K)
    {M : L → Operator X} (m : POVM M) :
    ∃ T U, Reads R F B b M T ∧ Reads D F B b M U ∧
      ∀ f u, Eigen F f u → weight u = 1 → ∀ S : A ⊕ Y → Finset L,
        |LampOrder.total U u B S - LampOrder.total T u B (fun i => S (.inl i))| < δ := by
  obtain ⟨ε,e,l,w⟩ := q
  obtain ⟨T,x,g,t⟩ := R.sample_joint b B v s c m
  obtain ⟨U,y,h,r⟩ := D.sample_joint b B v s c m
  exact ⟨T,U,⟨x,g,t⟩,⟨y,h,r⟩,fun _ _ j i S =>
    (variation w e s m t r j i S).trans_lt l⟩

end ClockNetwork.LampOrder
