import Formal.ClockPhaseCodeOne

/-!
The dimension bound is sharp as a supremum, even for at most
746 labels with all other times before any earlier horizon.
No endpoint realization is needed for this conclusion.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PhaseCode
open Readout Resonance Register Offset Apparatus Grouped

open Spectrum Arithmetic Storage Density
open scoped ComplexConjugate
variable {a ε z : ℝ} {r : Fin 28 → ℝ}
open Onset Onset.Past FiniteDial
variable {p t : ℝ}

def possible (a z t : ℝ) : Set ℝ :=
  {p | ∃ (Y : Type) (_ : Fintype Y) (R : Rule levels a Y) (k : Y),
    Fintype.card Y ≤ 746 ∧ Function.Injective R.time ∧ R.time k = t ∧
    R.prob k = p ∧ ∀ j, j ≠ k → R.time j < z}

theorem upper {A : Type} [Fintype A] (R : Rule levels a A) (k : A) : R.prob k ≤ 1/28 := by
  have e := R.atom k
  rw [Fintype.card_fin] at e
  push_cast at e
  linarith

theorem sharp_cutoff (h : a ≠ 0) (o : z ≤ t) :
    Set.Ioo 0 (1/28) ⊆ possible a z t ∧ possible a z t ⊆ Set.Ioc 0 (1/28) ∧
      IsLUB (possible a z t) (1/28) := by
  have l : Set.Ioo 0 (1/28) ⊆ possible a z t := fun _ g => one h g.1 g.2 o
  have u : possible a z t ⊆ Set.Ioc 0 (1/28) := by
    rintro _ ⟨A,m,R,k,_,_,_,rfl,_⟩
    exact ⟨R.positive k,upper R k⟩
  refine ⟨l,u,fun _ j => (u j).2,?_⟩
  intro y b
  by_contra! r
  obtain ⟨x,v,w⟩ := exists_between (max_lt (by norm_num : (0:ℝ) < 1/28) r)
  exact ((max_lt_iff.mp v).2).not_ge (b (l ⟨(max_lt_iff.mp v).1,w⟩))

end ClockNetwork.PhaseCode
