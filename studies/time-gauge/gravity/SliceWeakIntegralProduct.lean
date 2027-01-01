import SliceWeakIntegralAction

/-! # Pointwise products and adjoints of operator fields -/
noncomputable section
namespace ADM.Slice
open Filter Set MeasureTheory Pair
open scoped Topology Pointwise
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1200000
open scoped InnerProductSpace
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {F : α → Op E} {a : α → ℝ} {H : β → Op E} {b : β → ℝ}

namespace WeakDensity
private theorem measurable_simple (h : WeakDensity μ F a) (v : SimpleFunc α E) :
    AEStronglyMeasurable (fun x => F x (v x)) μ := by
  classical
  have e : (fun x => F x (v x)) =
      fun x => ∑ w ∈ v.range, (v ⁻¹' {w}).indicator (fun y => F y w) x := by
    funext x
    rw [Finset.sum_eq_single_of_mem (v x) (v.mem_range_self x)]
    · rw [indicator_of_mem (show x ∈ v ⁻¹' {v x} from rfl)]
    intro w _ hw
    exact indicator_of_notMem (show x ∉ v ⁻¹' {w} from Ne.symm hw) _
  rw [e]
  exact Finset.aestronglyMeasurable_fun_sum _ fun w _ =>
    (h.measurable w).indicator (v.measurableSet_fiber w)

/-- No separability of the full Hilbert space is required for products. -/
theorem measurable_apply (h : WeakDensity μ F a) {v : α → E}
    (hv : AEStronglyMeasurable v μ) : AEStronglyMeasurable (fun x => F x (v x)) μ := by
  apply aestronglyMeasurable_of_tendsto_ae atTop
    (fun n : ℕ => h.measurable_simple (hv.stronglyMeasurable_mk.approx n))
  filter_upwards [hv.ae_eq_mk] with x hx
  rw [hx]
  exact ((F x).continuous.tendsto _).comp (hv.stronglyMeasurable_mk.tendsto_approx x)

theorem mul {T : α → Op E} {b : α → ℝ} (h : WeakDensity μ F a) (k : WeakDensity μ T b)
    (hi : Integrable (fun x => a x * b x) μ)
    (hs : Integrable (fun x => (a x * b x)^2) μ) :
    WeakDensity μ (fun x => F x * T x) (fun x => a x * b x) := by
  refine ⟨fun v => h.measurable_apply (k.measurable v),?_,hi,hs⟩
  filter_upwards [h.bound,k.bound,h.nonneg] with x hx hy ha
  exact (norm_mul_le _ _).trans (mul_le_mul hx hy (norm_nonneg _) ha)

theorem mul_bounded [IsFiniteMeasure μ] {T : α → Op E} {A B : ℝ}
    (h : WeakDensity μ F (fun _ => A)) (k : WeakDensity μ T (fun _ => B)) :
    WeakDensity μ (fun x => F x * T x) (fun _ => A * B) :=
  h.mul k (integrable_const _) (integrable_const _)

section Hilbert
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] {F : α → Op E}

/-- Adjointing the integral always works in matrix elements even if
the adjoint field is not strongly measurable on every vector. -/
theorem adjoint_inner (h : WeakDensity μ F a) (u v : E) :
    ⟪u,ContinuousLinearMap.adjoint h.mean v⟫_ℂ =
      ∫ x, ⟪u,ContinuousLinearMap.adjoint (F x) v⟫_ℂ ∂μ := by
  simp only [ContinuousLinearMap.adjoint_inner_right]
  rw [← inner_conj_symm,h.inner_mean,← integral_conj]
  simp only [inner_conj_symm]

theorem adjoint (h : WeakDensity μ F a)
    (ha : ∀ v, AEStronglyMeasurable (fun x => ContinuousLinearMap.adjoint (F x) v) μ) :
    WeakDensity μ (fun x => ContinuousLinearMap.adjoint (F x)) a := by
  refine ⟨ha,?_,h.integrable,h.square⟩
  filter_upwards [h.bound] with x hx
  rwa [ContinuousLinearMap.adjoint.norm_map]
end Hilbert
#print axioms measurable_apply
#print axioms mul_bounded
#print axioms adjoint_inner
#print axioms adjoint
end WeakDensity
end ADM.Slice
