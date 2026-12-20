import Formal.ClockLampLimitDecoder

/-!
A physical readout is a conserved joint POVM with the stated
phase and lamp statistics on the free energy sectors. Its
possible scores depend only on the two reported tables.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampLimit
open Readout Resonance Register Offset Apparatus Grouped

open Spectrum HiddenBit Arithmetic
open scoped ComplexConjugate
open Stationary Storage Selection
variable {X : Type} [Fintype X] {F K P : Operator X} {e : ℝ}
open FiniteDial LampDecision Onset
variable {a : ℝ} {A : Type} [Fintype A] (R : Rule levels a A)
variable (B : Bands K levels) (W : HiddenBit.Twins F K P e)

def achieved (T : A × ZMod 2 → Operator (X × Fin 28)) (U V : X × Fin 28 → ℂ) :=
  {v | ∃ d, admissible d ∧
    LampDecision.score (fun i => mean (T i) U) (fun i => mean (T i) V) d = v}

def readings : Set ℝ :=
  {v | ∃ T : A × ZMod 2 → Operator (X × Fin 28),
    Reservoir.POVM T ∧ (∀ i, Commute (Stationary.joint F K levels a) (T i)) ∧
    Reports R F B e (Storage.choice P) T ∧ v ∈ achieved T (mark B W.u) (mark B W.v)}

theorem reports {T : A × ZMod 2 → Operator (X × Fin 28)}
    (g : Reports R F B e (Storage.choice P) T) :
    achieved T (mark B W.u) (mark B W.v) =
    scores (R.table e B P W.u) (R.table e B P W.v) := by
  have l : (fun i => mean (T i) (mark B W.u)) = LampDecision.joint (R.table e B P W.u) :=
    funext fun i => g _ _ W.first i.1 i.2
  have r : (fun i => mean (T i) (mark B W.v)) = LampDecision.joint (R.table e B P W.v) :=
    funext fun i => g _ _ W.second i.1 i.2
  rw [achieved,l,r,scores]

theorem exact_scores (f : SymmetricOp F) (s : SymmetricOp K) (c : Commute F K) (p : Sharp P) :
    readings R B W = scores (R.table e B P W.u) (R.table e B P W.v) := by
  ext v
  constructor
  · rintro ⟨T,_,_,g,o⟩
    exact reports R B W g ▸ o
  obtain ⟨T,q,h,g⟩ := R.sample_joint e B f s c (binary p)
  intro j
  exact ⟨T,q,h,g,(reports R B W g).symm ▸ j⟩

end ClockNetwork.LampLimit
