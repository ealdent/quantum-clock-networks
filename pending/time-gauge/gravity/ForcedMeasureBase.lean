import ForcedResidual
import ForcedLower
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Positive measures on the chosen tests

No measurable structure on the whole configuration space is needed.
All integrability assumptions concern the specified test subspace.
-/
noncomputable section
namespace ADM.Quantum.Forced
open TorusSpace Wheeler HJ MeasureTheory
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 900000

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Representation of a functional by sampling smooth configurations.
No condition is imposed on the extension of ℓ outside W. -/
structure Law (W : Submodule ℂ Wave) (ℓ : Wave →ₗ[ℂ] ℂ) (μ : Measure Ω) (σ : Ω → Q) : Prop where
  integrable : ∀ {p : Wave}, p ∈ W → Integrable (fun x => p.val (σ x)) μ
  eval : ∀ {p : Wave}, p ∈ W → ℓ p = ∫ x, p.val (σ x) ∂μ

def inverseMoment : Wave := ∑ i : I, atom (lowerSq i)

theorem inverseMoment_value (z : Q) :
    inverseMoment.val z = ((∑ i : I, region.calculus.value z (lowerSq i) : ℝ) : ℂ) := by
  simp only [inverseMoment,Fin.sum_univ_three,Submodule.coe_add,Pi.add_apply,atom_apply,
    Complex.ofReal_add]

theorem inverseMoment_pos (z : Q) : 0 < (inverseMoment.val z).re := by
  rw [inverseMoment_value,Complex.ofReal_re,Fin.sum_univ_three]
  exact add_pos (add_pos (lowerSq_pos 0 z) (lowerSq_pos 1 z)) (lowerSq_pos 2 z)

namespace Law
variable {W : Submodule ℂ Wave} {ℓ : Wave →ₗ[ℂ] ℂ} {μ : Measure Ω} {σ : Ω → Q}
  {p : Wave} (h : Law W ℓ μ σ)
include h

theorem ordered : Ordered W ℓ := by
  intro p hp hpos
  let F := fun x => (p.val (σ x)).re
  have e : (fun x => p.val (σ x)) = fun x => (F x : ℂ) := by
    funext x
    obtain ⟨r,_,hr⟩ := hpos (σ x)
    simp only [F,hr,Complex.ofReal_re]
  refine ⟨∫ x, F x ∂μ,integral_nonneg (fun x => nonneg_re (hpos (σ x))),?_⟩
  rw [h.eval hp,e,integral_complex_ofReal]

theorem re_eval (hp : p ∈ W) :
    (ℓ p).re = ∫ x, (p.val (σ x)).re ∂μ := by
  rw [h.eval hp]
  exact (integral_re (h.integrable hp)).symm

variable [IsProbabilityMeasure μ]

theorem normalized (hs : seed ∈ W) : ℓ seed = 1 := by
  rw [h.eval hs]
  simp [seed_apply]

theorem strict_pos (hp : p ∈ W) (hpos : ∀ z, 0 < (p.val z).re) : 0 < (ℓ p).re := by
  rw [h.re_eval hp]
  have hi : Integrable (fun x => (p.val (σ x)).re) μ := (h.integrable hp).re
  apply (integral_pos_iff_support_of_nonneg (fun x => (hpos (σ x)).le) hi).mpr
  have e : Function.support (fun x => (p.val (σ x)).re) = Set.univ := by
    exact Set.eq_univ_of_forall fun x => (hpos (σ x)).ne'
  rw [e,measure_univ]
  exact one_pos

end Law
#print axioms inverseMoment_value
#print axioms inverseMoment_pos
#print axioms Law.ordered
#print axioms Law.re_eval
#print axioms Law.normalized
#print axioms Law.strict_pos
end ADM.Quantum.Forced
