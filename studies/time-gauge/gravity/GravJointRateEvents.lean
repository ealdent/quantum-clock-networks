import GravJointRateFlow

/-! # Sharp log-variance events in the joint Hilbert space -/

noncomputable section
namespace ADM.Quantum.GravJoint.Rate
open MeasureTheory Set Filter Polynomial
open HalfFock.Dilation (Weighted μ WJ WJ_ae evolution evolution_ae factor corrected)
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2160

variable {S T : Set ℝ}

private def part (hs : MeasurableSet S) (v : Space) : Space :=
  ((Lp.memLp v).indicator hs).toLp _

private theorem part_ae (hs : MeasurableSet S) (v : Space) :
    ⇑(part hs v) =ᵐ[μ] S.indicator ⇑v := MemLp.coeFn_toLp _

private def cut (hs : MeasurableSet S) : Space →ₗ[ℂ] Space where
  toFun := part hs
  map_add' v w := by
    apply Lp.ext
    filter_upwards [part_ae hs (v+w),Lp.coeFn_add v w,part_ae hs v,part_ae hs w,
      Lp.coeFn_add (part hs v) (part hs w)] with t a b c d e
    by_cases ht : t ∈ S <;>
      simp only [a,b,c,d,e,ht,Pi.add_apply,indicator_of_mem,indicator_of_notMem,
        not_false_eq_true,zero_add]
  map_smul' z v := by
    apply Lp.ext
    filter_upwards [part_ae hs (z • v),Lp.coeFn_smul z v,part_ae hs v,
      Lp.coeFn_smul z (part hs v)] with t a b c d
    by_cases ht : t ∈ S <;> simp [a,b,c,d,ht]

def logEvent (hs : MeasurableSet S) : Space →L[ℂ] Space :=
  (cut (hs.preimage Real.measurable_log)).mkContinuous 1 (by
    intro v
    rw [one_mul]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [part_ae (hs.preimage Real.measurable_log) v] with t e
    change ‖part (hs.preimage Real.measurable_log) v t‖ ≤ _
    rw [e]
    exact norm_indicator_le_norm_self _ _)

theorem logEvent_ae (hs : MeasurableSet S) (v : Space) :
    ⇑(logEvent hs v) =ᵐ[μ] (Real.log ⁻¹' S).indicator ⇑v :=
  part_ae (hs.preimage Real.measurable_log) v

theorem logEvent_univ (v : Space) : logEvent MeasurableSet.univ v = v := by
  apply Lp.ext
  simpa only [preimage_univ,indicator_univ] using logEvent_ae MeasurableSet.univ v

theorem logEvent_inter (hs : MeasurableSet S) (ht : MeasurableSet T) (v : Space) :
    logEvent hs (logEvent ht v) = logEvent (hs.inter ht) v := by
  apply Lp.ext
  filter_upwards [logEvent_ae hs (logEvent ht v),logEvent_ae ht v,
    logEvent_ae (hs.inter ht) v] with t a b c
  by_cases hx : Real.log t ∈ S <;> by_cases hy : Real.log t ∈ T <;> simp [a,b,c,hx,hy]

theorem logEvent_selfAdjoint (hs : MeasurableSet S) : IsSelfAdjoint (logEvent hs) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro v w
  simp only [ContinuousLinearMap.coe_coe,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [logEvent_ae hs v,logEvent_ae hs w] with t e k
  by_cases ht : Real.log t ∈ S <;> simp [e,k,ht]

theorem logEvent_inner (hs : MeasurableSet S) (v w : Space) :
    ⟪v,logEvent hs w⟫_ℂ = ∫ t in (Real.log ⁻¹' S), ⟪v t,w t⟫_ℂ ∂μ := by
  rw [L2.inner_def,← integral_indicator (hs.preimage Real.measurable_log)]
  apply integral_congr_ae
  filter_upwards [logEvent_ae hs w] with t e
  by_cases ht : Real.log t ∈ S <;> simp [e,ht]

theorem logEvent_countable (A : ℕ → Set ℝ) (hA : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (Function.onFun Disjoint A)) (v w : Space) :
    HasSum (fun i => ⟪v,logEvent (hA i) w⟫_ℂ)
      ⟪v,logEvent (MeasurableSet.iUnion hA) w⟫_ℂ := by
  simp_rw [logEvent_inner,preimage_iUnion]
  refine hasSum_integral_iUnion (fun i => (hA i).preimage Real.measurable_log) ?_
    (L2.integrable_inner (𝕜:=ℂ) v w).integrableOn
  intro i j hij
  exact Disjoint.preimage Real.log (hd hij)

theorem norm_sq (v : Space) : ‖v‖^2 = ∫ t, ‖v t‖^2 ∂μ := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow,← integral_complex_ofReal]
  refine (inner_self_eq_norm_sq_to_K (𝕜:=ℂ) v).symm.trans ?_
  rw [L2.inner_def]
  apply integral_congr_ae
  exact Eventually.of_forall fun t => by
    dsimp only
    rw [Complex.ofReal_pow]
    exact inner_self_eq_norm_sq_to_K (𝕜:=ℂ) (v t)

theorem logEvent_norm_sq (hs : MeasurableSet S) (v : Space) :
    ‖logEvent hs v‖^2 = ∫ t, (Real.log ⁻¹' S).indicator (fun x => ‖v x‖^2) t ∂μ := by
  rw [norm_sq]
  apply integral_congr_ae
  filter_upwards [logEvent_ae hs v] with t e
  by_cases ht : Real.log t ∈ S <;> simp [e,ht]

theorem logEvent_scale (s : ℝ) (hs : MeasurableSet S) (v : Space) :
    logEvent hs (scale s v) =
      scale s (logEvent (hs.preimage (measurable_id.sub (measurable_const (a:=s)))) v) := by
  let ht := hs.preimage (measurable_id.sub (measurable_const (a:=s)))
  apply Lp.ext
  filter_upwards [logEvent_ae hs (scale s v),scale_ae s (logEvent ht v),
    scaled_ae s (logEvent_ae ht v),scale_ae s v,HalfFock.Dilation.law_pos] with t a b c d h
  rw [a,b,c]
  by_cases e : Real.log t ∈ S <;>
    simp [d,Real.log_mul (Real.exp_pos s).ne' h.ne',e]

theorem logEvent_evolve (s : ℝ) (hs : MeasurableSet S) (v : Space) :
    logEvent hs (evolve s v) =
      evolve s (logEvent (hs.preimage (measurable_id.sub (measurable_const (a:=(3/2)*s)))) v) :=
  logEvent_scale _ hs v

theorem logEvent_tensor (hs : MeasurableSet S) (x y : Weighted) :
    logEvent hs (tensor x y) = tensor (HalfFock.Dilation.logEvent hs x) y := by
  apply Lp.ext
  filter_upwards [logEvent_ae hs (tensor x y),tensor_ae x y,
    tensor_ae (HalfFock.Dilation.logEvent hs x) y,HalfFock.Dilation.logEvent_ae hs x]
    with t a b c d
  by_cases ht : Real.log t ∈ S <;> simp [a,b,c,d,ht]

#print axioms logEvent_inter
#print axioms logEvent_selfAdjoint
#print axioms logEvent_countable
#print axioms logEvent_norm_sq
#print axioms logEvent_evolve
#print axioms logEvent_tensor
end ADM.Quantum.GravJoint.Rate
