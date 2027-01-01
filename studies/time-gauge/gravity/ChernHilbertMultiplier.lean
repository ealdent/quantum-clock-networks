import ChernHilbertBand
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # The real coordinate as a bounded self-adjoint operator -/
noncomputable section
namespace ADM.Quantum.Chern.Hilbert
open MeasureTheory Filter Set
open scoped InnerProductSpace Polynomial

variable {K : Set ℝ} (μ : Measure K)

section Bounded
variable (f : K → ℂ) (hm : Measurable f) {c : ℝ} (hb : ∀ᵐ x ∂μ, ‖f x‖ ≤ c)

include hm hb in
private theorem mem (v : Space μ) : MemLp (fun x => f x * v x) 2 μ := by
  apply (Lp.memLp v).of_le_mul (c := c)
    (hm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable v))
  filter_upwards [hb] with x hx
  rw [Pi.mul_apply,norm_mul]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

private def times : Space μ →ₗ[ℂ] Space μ where
  toFun v := (mem μ f hm hb v).toLp _
  map_add' v w := by
    apply Lp.ext
    filter_upwards [(mem μ f hm hb (v+w)).coeFn_toLp,Lp.coeFn_add v w,
      Lp.coeFn_add ((mem μ f hm hb v).toLp _) ((mem μ f hm hb w).toLp _),
      (mem μ f hm hb v).coeFn_toLp,(mem μ f hm hb w).coeFn_toLp] with x h i j a b
    simp only [h,i,j,a,b,Pi.add_apply,mul_add]
  map_smul' z v := by
    apply Lp.ext
    filter_upwards [(mem μ f hm hb (z • v)).coeFn_toLp,Lp.coeFn_smul z v,
      Lp.coeFn_smul z ((mem μ f hm hb v).toLp _),(mem μ f hm hb v).coeFn_toLp] with x h i j a
    simp only [h,i,j,a,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_left_comm]

def multiply : Space μ →L[ℂ] Space μ :=
  (times μ f hm hb).mkContinuous c (by
    intro v
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [(mem μ f hm hb v).coeFn_toLp,hb] with x h hx
    change ‖(mem μ f hm hb v).toLp _ x‖ ≤ _
    rw [h,norm_mul]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _))

theorem multiply_ae (v : Space μ) : ⇑(multiply μ f hm hb v) =ᵐ[μ] fun x => f x * v x :=
  (mem μ f hm hb v).coeFn_toLp

end Bounded

variable [CompactSpace K]

def op (a : C(K,ℂ)) : Space μ →L[ℂ] Space μ :=
  multiply μ a a.continuous.measurable (Eventually.of_forall fun x => a.norm_coe_le_norm x)

theorem op_ae (a : C(K,ℂ)) (v : Space μ) :
    ⇑(op μ a v) =ᵐ[μ] fun x => a x * v x := multiply_ae _ _ _ _ _

def cs : Space μ →L[ℂ] Space μ := op μ (coordinate K)

theorem cs_ae (v : Space μ) : ⇑(cs μ v) =ᵐ[μ] fun x => coordinate K x * v x :=
  op_ae μ _ _

theorem cs_selfAdjoint : IsSelfAdjoint (cs μ) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro v w
  simp only [ContinuousLinearMap.coe_coe,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [cs_ae μ v,cs_ae μ w] with x h k
  rw [h,k]
  simp only [RCLike.inner_apply,map_mul,coordinate_apply,Complex.conj_ofReal]
  ring

theorem cs_realize [IsFiniteMeasure μ] (P : ℂ[X]) :
    cs μ (realize μ P) = realize μ (Polynomial.X * P) := by
  apply Lp.ext
  filter_upwards [cs_ae μ (realize μ P),realize_ae μ P,realize_ae μ (Polynomial.X * P)]
    with x h i j
  rw [h,i,j,Polynomial.eval_mul,Polynomial.eval_X]

theorem no_eigenvector [NoAtoms μ] (v : Space μ) (hv : v ≠ 0) (z : ℂ) :
    cs μ v ≠ z • v := by
  have thin : ∀ᵐ x ∂μ, coordinate K x ≠ z := by
    rw [ae_iff]
    simpa only [ne_eq,not_not] using
      ((countable_singleton z).preimage (coordinate_injective K)).measure_zero μ
  intro e
  apply hv
  apply Lp.ext
  filter_upwards [cs_ae μ v,Lp.coeFn_smul z v,thin,Lp.coeFn_zero ℂ 2 μ] with x h i j k
  rw [e,i,Pi.smul_apply,smul_eq_mul] at h
  rw [k]
  exact (mul_eq_mul_right_iff.mp h).resolve_left (Ne.symm j)

#print axioms multiply_ae
#print axioms cs_selfAdjoint
#print axioms cs_realize
#print axioms no_eigenvector
end ADM.Quantum.Chern.Hilbert
