import ClockFlow.MetricWeight

/-! The graph interpolation input follows from scalar spectral
measures with finite second moments and the bounded resolvents. -/
noncomputable section
namespace ClockFlow.Ratio
open InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {A B T R : E →L[ℂ] E} {U V : E ≃ₗᵢ[ℂ] E}
  {Γ : E → E → Prop} {x y h k z : E} {c : ℝ}

open MeasureTheory Set Real Filter Topology
variable {μ : Measure ℝ} [IsFiniteMeasure μ]

theorem arc_meas (μ : Measure ℝ) (n : ℕ) : AEStronglyMeasurable (arc n) μ := by
  have a : Continuous (arc n) := (continuous_id.pow 2).mul
    (continuous_arctan.comp ((continuous_id.pow 2).mul continuous_const))
  exact a.aestronglyMeasurable

omit [IsFiniteMeasure μ] in
theorem window (p : Integrable (fun r : ℝ => r^2) μ) (n : ℕ) :
    Integrable (Function.uncurry weight) (μ.prod (volume.restrict (Ioc (0:ℝ) n))) := by
  apply (integrable_prod_iff weight_cont.aestronglyMeasurable).mpr
  refine ⟨Filter.Eventually.of_forall (weight_int n),?_⟩
  have e (r t : ℝ) : ‖Function.uncurry weight (r,t)‖ = weight r t := by
    rw [Function.uncurry,Real.norm_eq_abs,abs_of_nonneg]
    unfold weight
    positivity
  simp only [e,weight_value]
  exact (p.const_mul (π/2)).mono' (arc_meas μ n) (Filter.Eventually.of_forall (arc_bound n))

theorem limit (p : Integrable (fun r : ℝ => r^2) μ) :
    Tendsto (fun n : ℕ => ∫ t in Ioc (0:ℝ) n, ∫ r, weight r t ∂μ)
      atTop (𝓝 (π/2 * ∫ r, r^2 ∂μ)) := by
  have a := tendsto_integral_of_dominated_convergence (F := arc) (f := fun r => π/2*r^2)
    _ (arc_meas μ) (p.const_mul (π/2))
    (fun n => Filter.Eventually.of_forall (arc_bound n)) (Filter.Eventually.of_forall arc_limit)
  have h (n : ℕ) : (∫ t in Ioc (0:ℝ) n, ∫ r, weight r t ∂μ) = ∫ r, arc n r ∂μ := by
    rw [← integral_integral_swap (window p n)]
    simp only [weight_value]
  simp only [h]
  rwa [integral_const_mul] at a

/-- The spectral theorem supplies this data for a positive
self-adjoint operator R, taking v=(1+t²R⁴)⁻¹x. -/
structure Power (Γ : E → E → Prop) where
  dual : SelfDual Γ
  law : E → Measure ℝ
  fin : ∀ x, IsFiniteMeasure (law x)
  moment : ∀ x y, Γ x y → Integrable (fun r : ℝ => r^2) (law x) ∧
    (∫ r, r^2 ∂law x) = ‖y‖^2
  cutoff : ∀ x t, 0 < t → ∃ v w r, Twice Γ v w ∧ Twice Γ w r ∧
    x=v+t^2 • r ∧ (∫ s, weight s t ∂law x)=cost x t v w

def Power.metric (p : Power Γ) : MetricGraph Γ where
  energy x t := ∫ r, weight r t ∂p.law x
  dual := p.dual
  solve := p.cutoff
  int x y h n := by
    haveI := p.fin x
    exact (window (p.moment x y h).1 n).integral_prod_right
  value x y h := by
    haveI := p.fin x
    rw [← (p.moment x y h).2]
    exact limit (p.moment x y h).1

end ClockFlow.Ratio
