import Formal.ClockRayBasisSplit

/-!
Choose the labels from the first family alone. Agreement on the selected projectors determines the action of a unitary on every projector in the original list.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.RayBasis
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X]
variable {U V : Mat X} {x y : X → ℂ} {a b : ℂ}
variable {f g : Y → X → ℂ} {s t r : Finset Y} {i j : Y}

def Determines (f : Y → X → ℂ) (s t : Finset Y) :=
  ∀ U V : Mat X, BasisChange U → BasisChange V → Agree f s U V → Agree f t U V

theorem join (p : Part f s t) (h : Determines f r (rest f s t)) :
    Determines f (s ∪ r) t := by
  intro U V u v b i y
  by_cases a : f i ∈ space f s
  · exact fixes p.linked u v (fun j q => b j (mem_union_left _ q)) a
  exact h U V u v (fun j q => b j (mem_union_right _ q)) i (mem_filter.mpr ⟨y,a⟩)

theorem select (h : Normal f) (t : Finset Y) :
    ∃ s, s ⊆ t ∧ s.card ≤ rank f t ∧ Determines f s t := by
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    rcases t.eq_empty_or_nonempty with rfl|l
    · exact ⟨∅,Subset.rfl,by simp,fun _ _ _ _ e => e⟩
    obtain ⟨s,p⟩ := grow h l
    obtain ⟨r,a,b,k⟩ := ih _ (smaller p)
    refine ⟨s ∪ r,union_subset p.inside (a.trans (smaller p).1),?_,join p k⟩
    exact (card_union_le _ _).trans ((Nat.add_le_add p.size b).trans (budget p))

theorem dimension (f : Y → X → ℂ) (t : Finset Y) : rank f t ≤ Fintype.card X := by
  simpa [rank,Module.finrank_pi] using Submodule.finrank_le (space f t)

variable [Fintype Y]

theorem common (h : Normal f) :
    ∃ s, s.card ≤ rank f univ ∧ Determines f s univ := by
  obtain ⟨s,_,b,p⟩ := select h univ
  exact ⟨s,b,p⟩

end ClockNetwork.RayBasis
