import Formal.ClockQuadratureSlices

/-!
The only possible silent entanglement in a sharp shell
is inside a block degenerate on both sides. A shell is
thin here if none of its matched energy pairs admits such
a block. Either local spectrum being simple suffices.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Quadrature
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates Selection Witness ClockTrials
open scoped ComplexConjugate
variable {X Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype I]
variable {A : X → ℝ} {B : Y → ℝ} {ρ : Mat (X × Y)}
variable {i j : X × Y} {s t g a b ε : ℝ} {z : ℂ} {f : Bool}
open Real
variable {w : Fin 5 → ℝ} {x y : ℝ}
variable {E : ℝ} {K : Type} [Fintype K]

def Thin (A : X → ℝ) (B : Y → ℝ) (E : ℝ) :=
  ∀ i j : X × Y, EnergyShell.energy A B i = E → EnergyShell.energy A B j = E →
    A i.1 = A j.1 → i.1 = j.1 ∨ i.2 = j.2

omit [Fintype X] [Fintype Y] in
theorem simple (E : ℝ) (h : Function.Injective A ∨ Function.Injective B) : Thin A B E := by
  intro i j p q a
  rcases h with h|h
  · exact Or.inl (h a)
  rw [EnergyShell.energy,a] at p
  exact Or.inr (h (add_left_cancel (p.trans q.symm)))

theorem quiet_products (c : Thin A B E) (u : Confined A B E ρ)
    (h : State ρ) (b : ¬Active A ρ) : EnergyShell.Separable ρ := by
  obtain ⟨v,e⟩ := ProgramPacking.rays h.positive
  let L : X × Y → Label A B E := fun x => lhs A B E x.1
  have g : ∀ i j, ρ i j ≠ 0 → L i = L j := by
    intro i j r
    apply Subtype.ext
    exact Classical.byContradiction fun a => b ⟨i,j,r,a⟩
  have p (t : Label A B E × X × Y) (i : X × Y) (a : slice L v t i ≠ 0) :
      EnergyShell.energy A B i = E ∧ A i.1 = t.1.val := by
    have l : L i = t.1 := Classical.byContradiction fun w =>
      a (by simp [slice,EnergyShell.sector,w])
    have n : v t.2 i ≠ 0 := by simpa [slice,EnergyShell.sector,l] using a
    exact ⟨band e u _ i n,congrArg Subtype.val l⟩
  refine separable h (decompose L v e g) fun t i j a d =>
    c i j (p t i a).1 (p t j d).1 ((p t i a).2.trans (p t j d).2.symm)

end ClockNetwork.Quadrature
