import Formal.ClockFlatClockSharp

/-!
Use the matching basis labels (i,i) of two clocks.
Choose complementary local spectra, so that even for
degenerate spectra the whole preparation lies in a
single eigenspace of the joint energy.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FlatClock
open Readout Resonance Register Offset Apparatus Grouped

open OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open scoped ComplexConjugate ComplexOrder
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {F H : Z → ℝ} {ρ σ : Mat Z} {T : Operator Z} {M : Operator (I → Z)}
variable {p q : I → Z → ℂ} {d : Z → ℂ} {S R : Finset Z} {v w : Z → ℂ}
variable {i j : Z} {s t : ℝ} {f : Bool}
variable {A B : Z → ℝ} {E : ℝ} {x y : Z × Z}


def matched (Z : Type) [Fintype Z] := univ.image (fun i : Z => (i,i))
def clock (Z : Type) [Fintype Z] := state (matched Z)

theorem labels (Z : Type) [Fintype Z] : (matched Z).card = Fintype.card Z := by
  rw [matched,card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),card_univ]

theorem selected : x ∈ matched Z ↔ x.1 = x.2 := by
  cases x
  simp [matched]

theorem member (i : Z) : (i,i) ∈ matched Z := selected.mpr rfl

theorem present (b : clock Z x y ≠ 0) : x ∈ matched Z ∧ y ∈ matched Z :=
  ⟨Classical.byContradiction fun e => b (row_zero e y),
    Classical.byContradiction fun e => b (col_zero e x)⟩

theorem level (p : ∀ i, A i + B i = E) (a : x ∈ matched Z) :
    EnergyShell.energy A B x = E := by
  rw [EnergyShell.energy,selected.mp a,p]

theorem confined (p : ∀ i, A i + B i = E) : Confined A B E (clock Z) :=
  fun _ _ b => ⟨level p (present b).1,level p (present b).2⟩

theorem conserved (p : ∀ i, A i + B i = E) : Commute (totalLaw A B) (clock Z) := by
  show _ * _ = _ * _
  ext x y : 1
  rw [totalLaw,Matrix.diagonal_mul,Matrix.mul_diagonal]
  by_cases g : clock Z x y = 0
  · rw [g,zero_mul,mul_zero]
  have e := confined p x y g
  rw [e.1,e.2,mul_comm]

theorem law (p : ∀ i, A i + B i = E) (e : A i ≠ A j) :
    State (clock Z) ∧ Commute (totalLaw A B) (clock Z) ∧
    (clock Z).rank + 1 = Fintype.card Z ∧
    ∀ n, Achievable (EnergyShell.energy A B) (ExchangeRead.localFreq A) (clock Z) n ↔
      Fintype.card Z ≤ n := by
  have g := sharp (H:=EnergyShell.energy A B) (F:=ExchangeRead.localFreq A)
    (fun _ a _ b => (level p a).trans (level p b).symm) (member i) (member j) e
  rw [labels] at g
  exact ⟨g.1,conserved p,g.2.2⟩

end ClockNetwork.FlatClock
