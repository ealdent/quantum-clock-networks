import EscapeConstraints

/-! # The price of the expanding-metric limit

Positivity cannot survive even linear extension by the mean volume.
There is no countably additive sampling of smooth configurations
with the required integrable inverse-volume moment.
-/
noncomputable section
namespace ADM.Quantum.Escape
open TorusSpace Wheeler HJ Weight Weight.OrderTest MeasureTheory
set_option maxHeartbeats 980000
set_option synthInstance.maxHeartbeats 200000

variable {B : Set ℝ} {c : ℝ} (hc : c ∈ B)

/-- No closure or constraint hypothesis on the larger test space is needed. -/
theorem no_volume_extension {A : Submodule ℂ Wave} (i : domain (Allowed B) ≤ A)
    (hv : atom metric.v ∈ A) (ℓ : ↥A →ₗ[ℂ] ℂ)
    (he : ∀ p : domain (Allowed B), ℓ ⟨_,i p.property⟩ = state hc p) :
    ¬ (∀ p : A, (∀ z, Nonneg (p.val.val z)) → Nonneg (ℓ p)) := by
  intro hp
  let V : A := ⟨_,hv⟩
  let W : A := ⟨_,i (atom_mem (inverse_allowed B))⟩
  let E : A := ⟨_,i (seed_mem (Allowed B))⟩
  have hW : ℓ W = 0 := (he (label (inverse_allowed B))).trans (state_inverse hc)
  have hE : ℓ E = 1 := (he (unit (Allowed B))).trans (normalized hc)
  let a : ℝ := (ℓ V).re / 2 + 1
  let p : A := V + ((-(2*a) : ℝ) : ℂ) • E + ((a^2 : ℝ) : ℂ) • W
  have hz (z : Q) : Nonneg (p.val.val z) := by
    refine ⟨_,reciprocal_quadratic z a,?_⟩
    change (atom metric.v).val z + ((-(2*a) : ℝ) : ℂ) * seed.val z +
      ((a^2 : ℝ) : ℂ) * (atom metric.w).val z = _
    rw [atom_apply,atom_apply,seed_apply,mul_one,Complex.ofReal_neg,
      Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_mul]
    change (avg (region.read z metric.v) : ℂ) + _ +
      _ * (avg (region.read z metric.w) : ℂ) = _
    rw [read_v,read_w]
    push_cast
    ring
  obtain ⟨r,hr,er⟩ := hp p hz
  have ep : (ℓ p).re = (ℓ V).re - 2*a := by
    simp [p,hW,hE,sub_eq_add_neg]
  rw [er,Complex.ofReal_re] at ep
  unfold a at ep
  linarith

theorem no_sampling {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [NeZero μ]
    (q : Ω → Q) (hi : Integrable (fun x => region.calculus.value (q x) metric.w) μ) :
    (state hc (label (inverse_allowed B))).re ≠
      ∫ x, region.calculus.value (q x) metric.w ∂μ := by
  rw [state_inverse,Complex.zero_re]
  intro e
  obtain ⟨x,hx⟩ := ((integral_eq_zero_iff_of_nonneg
    (fun x => (inverse_positive (q x)).le) hi).mp e.symm).exists
  exact (inverse_positive (q x)).ne' hx

#print axioms no_volume_extension
#print axioms no_sampling
end ADM.Quantum.Escape
