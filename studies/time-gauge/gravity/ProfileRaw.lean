import ProfileHilbert

/-! # Raw ADM dilation forces every physical form to factor through zero variance -/
noncomputable section
namespace ADM.Quantum.ProfileScale
open TorusSpace Wheeler HJ Weight Polynomial
open HalfFock (P)
open HalfFock.Variance (poly poly_eval moment)
open HalfFock.Dilation (euler corrected)
open scoped ComplexConjugate
set_option synthInstance.maxHeartbeats 252000
set_option maxHeartbeats 1170000

variable {G : L → Prop} (g : Graded G) (S : ↥(domain G) →ₗ[ℂ] P)

theorem raw_collapse (hS : Projected S) (ι : P →ₗ[ℂ] ↥(domain G)) (hι : ∀ p, S (ι p) = p)
    (F : HalfFock.Dilation.Form)
    (h : ∀ p q : domain G, F (reading S (momentum g p)) (reading S q) =
      F (reading S p) (reading S (momentum g q))) (a b : ℂ[X]) :
    F a b = conj (a.eval 0) * b.eval 0 * F 1 1 := by
  refine HalfFock.Dilation.uncorrected_scaled F (3/2) (by norm_num) ?_ a b
  intro a b
  obtain ⟨p,rfl⟩ := onto S ι hι a
  obtain ⟨q,rfl⟩ := onto S ι hι b
  have e := h p q
  rw [raw g S hS, raw g S hS] at e
  exact e

#print axioms raw_collapse
end ADM.Quantum.ProfileScale
