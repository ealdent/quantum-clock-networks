import TorusTomographyDecode
import TorusTomographyNecessity

/-! # Global finite tomography from projective motion on a clock interval -/
noncomputable section
namespace ADM.Quantum.TorusTomography
open Set Filter
open scoped Topology InnerProductSpace ComplexConjugate
open TorusUnitary (Path)
open TorusRead (read)
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 1100000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
attribute [local instance] TorusUnitary.Path.realE

variable {D : Submodule ℂ E} (A : Path E) (κ s : ℝ) {l h : ℝ}

/-- One finite family, one positive separation constant and one common stability
radius. The two inputs to each individual experiment lie in D. -/
theorem global_clock (hD : Dense (D : Set E)) (hs : s ∈ Icc l h) (hk : κ ≠ 0)
    (ha : Active A (Icc l h)) (hn : NoReturn A κ (Icc l h)) :
    ∃ P : Finset (Probe D), ∃ δ > 0, Resolves A κ s (Icc l h) P δ ∧
      (∀ t ∈ Icc l h, decode A κ s l h P δ (table A κ s P t) = t) ∧
      ∃ η > 0, ∀ B : Path E, (∀ r ∈ Icc l h, ‖B.H r - A.H r‖ ≤ η) →
        Resolves B κ s (Icc l h) P (δ/2) := by
  obtain ⟨P,δ,hd,hP⟩ := finite_lock A κ s hD isCompact_Icc hs hk ha hn
  exact ⟨P,δ,hd,hP,fun _ ht => hP.decode_exact hd ht,hP.stable hs hd⟩

theorem global_cutoffs (hD : Dense (D : Set E)) (hs : s ∈ Icc l h) (hk : κ ≠ 0)
    (ha : Active A (Icc l h)) (hn : NoReturn A κ (Icc l h))
    {α : Type} {L : Filter α} (F : α → Path E)
    (hF : ∀ ε > 0, ∀ᶠ j in L, ∀ r ∈ Icc l h, ‖(F j).H r - A.H r‖ < ε) :
    ∃ P : Finset (Probe D), ∃ δ > 0, Resolves A κ s (Icc l h) P δ ∧
      ∀ᶠ j in L, Resolves (F j) κ s (Icc l h) P (δ/2) := by
  obtain ⟨P,δ,hd,hP⟩ := finite_lock A κ s hD isCompact_Icc hs hk ha hn
  exact ⟨P,δ,hd,hP,hP.cutoffs hs hd F hF⟩

/-- The two physical hypotheses suffice, with no restrictions on the preparations. -/
theorem unrestricted (hs : s ∈ Icc l h) (hk : κ ≠ 0)
    (ha : Active A (Icc l h)) (hn : NoReturn A κ (Icc l h)) :
    ∃ P : Finset (Probe (⊤ : Submodule ℂ E)), ∃ δ > 0, Resolves A κ s (Icc l h) P δ :=
  finite_lock A κ s (by simp) isCompact_Icc hs hk ha hn

#print axioms global_clock
#print axioms global_cutoffs
#print axioms unrestricted
#print axioms criterion
#print axioms Resolves.decode_perturbed

end ADM.Quantum.TorusTomography
