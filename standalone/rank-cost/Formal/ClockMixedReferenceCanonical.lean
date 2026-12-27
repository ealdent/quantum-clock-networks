import Formal.ClockMixedReferencePurify

/-!
One nondegenerate direction per occupied energy. The amplitudes are
fixed by the energy probabilities of the mixed state and need no
knowledge of the system input or the effect being simulated.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.MixedReference
open Readout Resonance Register Offset Apparatus Grouped

open Selection Witness BinaryStates
open scoped ComplexOrder MatrixOrder Kronecker
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
variable {H P : Operator X} {K : Operator Y} {E : I → ℝ}

variable (D : Device H Y) (B : Bands D.law E)

def used (i : I) := 0 < probability (B.part i) D.σ
abbrev Support := {i : I // used D B i}

theorem support_le : Fintype.card (Support D B) ≤ Fintype.card I :=
  Fintype.card_le_of_injective Subtype.val Subtype.val_injective

theorem occupied_iff (v : J → Y → ℂ) (h : D.σ = ∑ j, ray (v j)) :
    used D B = fun i => (idle_bands J B).part i (purification D v h).state ≠ 0 := by
  funext i
  apply propext
  rw [used,← mass D v h B i]
  exact (weight_nn _).lt_iff_ne.trans (ne_comm.trans (not_congr (weight_zero _)))

def Reproduces (p : I → Prop) :=
  ∃ (_ : Fintype {i // p i}) (A : Challenge.Reader H {i // p i}),
    A.r.law = Monitor.paint (fun i => E i.val) ∧
    A.r.state = (fun i => (Real.sqrt (probability (B.part i.val) D.σ) : ℂ)) ∧
    ∀ ρ : Mat X, ρ.PosSemidef → D.yes ρ = probability (induced A) ρ

theorem canonical (s : SymmetricOp H) : Reproduces D B (used D B) := by
  obtain ⟨v,h⟩ := ProgramPacking.rays D.valid.positive
  rw [occupied_iff D B v h]
  let R := enlarged D v h
  let G := idle_bands Y B
  let V := copy R.r G
  let A := along R s _ V
  refine ⟨inferInstanceAs (Fintype (Live R.r G)),A,rfl,?_,?_⟩
  · funext i
    rw [← mass D v h B i.val]
    rfl
  intro ρ p
  apply extend _ _ A _ p
  intro x
  rw [show A.yes x = R.yes x from along_yes R s _ V x]
  exact (enlarged_yes D v h x).symm

end ClockNetwork.MixedReference
