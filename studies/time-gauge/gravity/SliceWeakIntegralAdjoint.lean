import SliceWeakIntegralProduct
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! # On a separable Hilbert space control of matrix elements suffices -/
noncomputable section
namespace ADM.Slice
open Filter Set MeasureTheory Pair
open scoped Topology Pointwise
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1200000
open scoped InnerProductSpace
open TopologicalSpace
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [SeparableSpace E] {F : α → Op E} {a : α → ℝ}

namespace WeakDensity
omit [CompleteSpace E] in
private theorem countable_basis {ι : Type*} (b : HilbertBasis ι ℂ E) : Countable ι := by
  let D (i : ι) := Metric.ball (b i) (1/2:ℝ)
  have hd : Pairwise (fun i j => Disjoint (D i) (D j)) := by
    intro i j hij
    apply Metric.ball_disjoint_ball
    have he : ‖b i - b j‖ ^ 2 = 2 := by
      rw [@norm_sub_sq ℂ,b.orthonormal.inner_eq_zero hij,
        b.orthonormal.norm_eq_one,b.orthonormal.norm_eq_one,map_zero]
      norm_num
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (b i - b j)]
  exact hd.countable_of_isOpen_disjoint (fun _ => Metric.isOpen_ball)
    (fun i => ⟨b i,Metric.mem_ball_self (by norm_num)⟩)

theorem measurable_of_matrix {v : α → E}
    (h : ∀ u : E, AEStronglyMeasurable (fun x => ⟪u,v x⟫_ℂ) μ) :
    AEStronglyMeasurable v μ := by
  classical
  obtain ⟨I,b,_⟩ := exists_hilbertBasis ℂ E
  letI := countable_basis b
  refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset I))
    (f:=fun S x => ∑ i ∈ S, b.repr (v x) i • b i) (fun S => ?_)
    (Eventually.of_forall fun x => b.hasSum_repr (v x))
  simp only [b.repr_apply_apply]
  exact S.aestronglyMeasurable_fun_sum fun i _ => (h (b i)).smul aestronglyMeasurable_const

theorem of_matrix [IsFiniteMeasure μ] {C : ℝ}
    (h : ∀ u v : E, AEStronglyMeasurable (fun x => ⟪u,F x v⟫_ℂ) μ)
    (hc : ∀ᵐ x ∂μ, ‖F x‖ ≤ C) : WeakDensity μ F (fun _ => C) :=
  bounded (fun v => measurable_of_matrix fun u => h u v) hc

theorem adjoint_separable (h : WeakDensity μ F a) :
    WeakDensity μ (fun x => ContinuousLinearMap.adjoint (F x)) a := by
  apply h.adjoint
  intro v
  apply measurable_of_matrix
  intro u
  simp only [ContinuousLinearMap.adjoint_inner_right]
  exact (h.measurable u).inner aestronglyMeasurable_const

#print axioms measurable_of_matrix
#print axioms of_matrix
#print axioms adjoint_separable
end WeakDensity
end ADM.Slice
