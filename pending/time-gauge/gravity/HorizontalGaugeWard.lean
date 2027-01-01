import HorizontalGaugeMeasure

/-! # From differentiating a transported measurement to the ordered spatial form -/
noncomputable section
namespace ADM.MovingGauge.Horizontal
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
open MeasureTheory Slice Slice.Pair
open scoped ComplexConjugate
variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    {T : Op G} {x : G}

/-- Differentiation of the observable is needed only on x. The
spatial coefficient itself is needed only applied to x. -/
structure Term (T : Op G) (x : G) where
  U : ℝ → Op G
  group : GroupLaw U
  base : G
  velocity : HasDerivAt (fun t => U t x) base 0
  push : G
  transport : HasDerivAt (fun t => U (-t) (T (U t x))) (-push) 0
  weight : G

namespace Term
theorem derivative (d : Term T x) :
    HasDerivAt (fun t => d.U t (T x)) (T d.base + d.push) 0 := by
  let s : ℝ → G := fun t => t⁻¹ • (d.U (-t) (T (d.U t x)) - T x)
  have hs : Tendsto s (𝓝[≠] (0:ℝ)) (𝓝 (-d.push)) := by
    simpa only [zero_add,neg_zero,d.group.zero,ContinuousLinearMap.one_apply,s] using
      d.transport.tendsto_slope_zero
  have ht : Tendsto (fun t => d.U t (s t)) (𝓝[≠] (0:ℝ)) (𝓝 (-d.push)) := by
    have h := (d.group.joint.tendsto (0,-d.push)).comp
      ((tendsto_nhdsWithin_of_tendsto_nhds (s:={(0:ℝ)}ᶜ) tendsto_id).prodMk_nhds hs)
    simpa only [Function.comp_def,id,d.group.zero,ContinuousLinearMap.one_apply] using h
  have hv : Tendsto (fun t : ℝ => T (t⁻¹ • (d.U t x - x))) (𝓝[≠] (0:ℝ)) (𝓝 (T d.base)) := by
    simpa only [Function.comp_def,zero_add,d.group.zero,ContinuousLinearMap.one_apply] using
      (T.continuous.tendsto _).comp d.velocity.tendsto_slope_zero
  rw [hasDerivAt_iff_tendsto_slope_zero,← sub_neg_eq_add]
  apply (hv.sub ht).congr
  intro t
  have hg : d.U t (d.U (-t) (T (d.U t x))) = T (d.U t x) := by
    rw [← ContinuousLinearMap.mul_apply,← d.group.add,add_neg_cancel,
      d.group.zero,ContinuousLinearMap.one_apply]
  simp only [s,zero_add,d.group.zero,ContinuousLinearMap.one_apply,← Complex.coe_smul,
    map_smul,map_sub,hg,smul_sub]
  abel

def form (d : Term T x) : ℂ :=
  (⟪T d.weight,d.base⟫_ℂ - ⟪deriv (fun t => d.U t (T x)) 0,d.weight⟫_ℂ)/2

theorem balance [CompleteSpace G] (d : Term T x) (ht : IsSelfAdjoint T) :
    -(2*d.form.re) = (⟪d.push,d.weight⟫_ℂ).re := by
  have hs : ⟪T d.weight,d.base⟫_ℂ = ⟪d.weight,T d.base⟫_ℂ := ht.isSymmetric _ _
  rw [form,d.derivative.deriv,hs,inner_add_left,Complex.div_ofNat_re,Complex.sub_re,
    Complex.add_re,← inner_conj_symm (T d.base) d.weight,Complex.conj_re]
  ring

variable {Ω ι : Type} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype ι]
    {T : Op (Lp ℂ 2 μ)} {x : Lp ℂ 2 μ}

/-- One finite shift. The scalar rate is the derivative of the
observable under a fixed shift, before multiplication by the coefficient. -/
theorem integral (d : ι → Term T x) (ht : IsSelfAdjoint T) (r w : ι → Ω → ℝ)
    (hr : ∀ i, ⇑(d i).push =ᵐ[μ] fun z => (r i z : ℂ) * x z)
    (hw : ∀ i, ⇑(d i).weight =ᵐ[μ] fun z => (w i z : ℂ) * x z) :
    Integrable (fun z => (∑ i, r i z * w i z) * ‖x z‖^2) μ ∧
    (∫ z, (∑ i, r i z * w i z) * ‖x z‖^2 ∂μ) = -(2*(∑ i, (d i).form).re) := by
  let F (i : ι) (z : Ω) := (⟪(d i).push z,(d i).weight z⟫_ℂ).re
  have hi (i : ι) := L2.integrable_inner (𝕜:=ℂ) (d i).push (d i).weight
  have he : (fun z => (∑ i, r i z * w i z) * ‖x z‖^2) =ᵐ[μ] fun z => ∑ i, F i z := by
    filter_upwards [ae_all_iff.mpr hr,ae_all_iff.mpr hw] with z hz he
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold F
    rw [hz i,he i,RCLike.inner_apply]
    have hm : (w i z : ℂ) * x z * conj ((r i z : ℂ) * x z) =
        ((r i z * w i z * ‖x z‖^2 : ℝ) : ℂ) := by
      rw [← Complex.normSq_eq_norm_sq]
      push_cast
      rw [map_mul,Complex.conj_ofReal,← Complex.mul_conj]
      ring
    rw [hm,Complex.ofReal_re]
  have hs (i : ι) : Integrable (F i) μ := (hi i).re
  refine ⟨(integrable_finset_sum _ (fun i _ => hs i)).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_finset_sum _ (fun i _ => hs i),Complex.re_sum,
    Finset.mul_sum,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(d i).balance ht,L2.inner_def]
  exact integral_re (hi i)

end Term
#print axioms Term.derivative
#print axioms Term.balance
#print axioms Term.integral
end ADM.MovingGauge.Horizontal
