import SliceBalanceIdentity

/-! # A first-order estimate requiring only the initial vector's derivative -/
noncomputable section
namespace ADM.Slice.GroupLaw
open Filter Set MeasureTheory Pair
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1050000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {U : ℝ → Op E} {W R : Op E}
namespace Balance

theorem phase_continuous (hu : GroupLaw U) (x : E) : Continuous (phase U x) := by
  have hc : Continuous (fun t => U t x) := hu.joint.comp (continuous_id.prodMk continuous_const)
  exact Complex.continuous_im.comp (continuous_const.inner hc)

theorem change_continuous (hu : GroupLaw U) (W R : Op E) (x : E) :
    Continuous (change U W R x) :=
  ((phase_continuous hu _).add (phase_continuous hu _)).sub
    (continuous_const.mul (phase_continuous hu _))

private theorem orbit_diff (hu : GroupLaw U) (t : ℝ) (x : E) :
    ‖U (-t) x - x‖ = ‖U t x - x‖ := by
  rw [← group_norm hu t (U (-t) x - x),map_sub,← ContinuousLinearMap.mul_apply,
    ← hu.add,add_neg_cancel,hu.zero,ContinuousLinearMap.one_apply,norm_sub_rev]

theorem estimate (hu : GroupLaw U) (hw : Pulse W R) (x : E) (t : ℝ) :
    |change U W R x t| ≤
      (‖first U W R x t‖ + ‖second U W R x t‖) * ‖U t x - x‖ +
        ‖kickBack U W R t‖ * ‖x‖^2 := by
  rw [identity hu hw]
  have he (y z : E) : |(⟪y,z⟫_ℂ).im| ≤ ‖y‖ * ‖z‖ :=
    (Complex.abs_im_le_norm _).trans (norm_inner_le_norm _ _)
  apply (abs_sub _ _).trans
  apply add_le_add
  · refine (abs_add_le _ _).trans ((add_le_add (he _ _) (he _ _)).trans ?_)
    rw [orbit_diff hu]
    exact le_of_eq (by ring)
  · refine (he _ _).trans ?_
    rw [group_norm hu]
    apply (mul_le_mul_of_nonneg_left ((kickBack U W R t).le_opNorm x) (norm_nonneg _)).trans
    exact le_of_eq (by ring)

private theorem continuous_sum (hu : GroupLaw U) (W R : Op E) (x : E) :
    Continuous (fun t => ‖first U W R x t‖ + ‖second U W R x t‖) := by
  have hc (y : E) : Continuous (fun t => U t y) :=
    hu.joint.comp (continuous_id.prodMk continuous_const)
  have hn : Continuous (fun t => U (-t) (W (U t x))) :=
    hu.joint.comp (continuous_id.neg.prodMk (W.continuous.comp (hc x)))
  exact ((R.continuous.comp hn).sub continuous_const).norm.add
    ((R.continuous.comp (hc (W x))).sub continuous_const).norm

/-- The two pulse orbits may individually have no derivative at all.
Only their combined imaginary parts are estimated at first order. -/
theorem rate (hu : GroupLaw U) (hw : Pulse W R) (hq : Quiet U W R)
    (x : ↥(domain U)) :
    Tendsto (fun t => change U W R x.val t / t) (𝓝[>] 0) (𝓝 0) := by
  have hi : R (W x.val) = x.val := by
    rw [← ContinuousLinearMap.mul_apply,hw.left,ContinuousLinearMap.one_apply]
  have h₀ : Tendsto (fun t => ‖first U W R x.val t‖ + ‖second U W R x.val t‖)
      (𝓝[>] 0) (𝓝 0) := by
    have h := ((continuous_sum hu W R x.val).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s:=Ioi 0))
    simpa only [first,second,neg_zero,hu.zero,ContinuousLinearMap.one_apply,hi,
      sub_self,norm_zero,zero_add] using h
  have hd : Tendsto (fun t : ℝ => ‖t⁻¹ • (U t x.val - x.val)‖)
      (𝓝[>] 0) (𝓝 ‖velocity U x‖) := by
    simpa only [zero_add,hu.zero,ContinuousLinearMap.one_apply] using
      (domain_deriv x).tendsto_slope_zero_right.norm
  change Tendsto (fun t : ℝ => ‖kickBack U W R t‖ / t) (𝓝[>] 0) (𝓝 0) at hq
  have he := (h₀.mul hd).add (hq.mul_const (‖x.val‖^2))
  rw [zero_mul,zero_mul,zero_add] at he
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ he)
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  rw [Real.norm_eq_abs,abs_div,abs_of_pos ht,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos ht]
  apply (div_le_div_of_nonneg_right (estimate hu hw x.val t) ht.le).trans
  exact le_of_eq (by ring)

#print axioms estimate
#print axioms rate
end Balance
end ADM.Slice.GroupLaw
