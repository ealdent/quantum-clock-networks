import GravConditionalBalance

/-! # A quantitative obstruction to a normalizable two-term constraint

The rate is fixed. The other term need only have real expectation in the
actual fibre vector, almost everywhere. No common domain under the flow,
boundedness, or measurable operator field is required.
-/

noncomputable section
namespace ADM.Quantum.GravJoint.Conditional
open MeasureTheory Set Filter Polynomial
open HalfFock.Dilation (Weighted μ WJ WJ_ae WJ_dense poly_mem norm_weighted)
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2160

open Rate (logEvent logEvent_ae logEvent_evolve evolve)
variable {S : Set ℝ} {v y w : Space}

/-- Necessary local reality condition on the output of any symmetric
operator acting separately on the gravitational fibres. -/
def FibreReal (v w : Space) : Prop :=
  ∀ᵐ t ∂μ, ⟪v t,w t⟫_ℂ = ⟪w t,v t⟫_ℂ

theorem FibreReal.event (h : FibreReal v w) (hs : MeasurableSet S) :
    ⟪logEvent hs v,logEvent hs w⟫_ℂ = ⟪logEvent hs w,logEvent hs v⟫_ℂ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [logEvent_ae hs v,logEvent_ae hs w,h] with t a b c
  by_cases e : Real.log t ∈ S <;> simp [a,b,e,c]

private theorem event_cross (hs : MeasurableSet S) (x z : Space) :
    ⟪logEvent hs x,logEvent hs z⟫_ℂ = ⟪logEvent hs x,z⟫_ℂ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [logEvent_ae hs x,logEvent_ae hs z] with t a b
  by_cases e : Real.log t ∈ S <;> simp [a,b,e]

private theorem reflect_norm (hs : MeasurableSet S) (x : Space) :
    ‖(2:ℂ) • logEvent hs x - x‖ = ‖x‖ := by
  apply Rate.norm_eq_of_norm
  filter_upwards [logEvent_ae hs x,Lp.coeFn_sub ((2:ℂ) • logEvent hs x) x,
    Lp.coeFn_smul (2:ℂ) (logEvent hs x)] with t a b c
  rw [b,Pi.sub_apply,c,Pi.smul_apply,a]
  by_cases e : Real.log t ∈ S <;> simp [e,two_smul]

private def current (hs : MeasurableSet S) (x z : Space) : ℂ :=
  Complex.I * (⟪logEvent hs x,logEvent hs z⟫_ℂ - ⟪logEvent hs z,logEvent hs x⟫_ℂ)

private theorem current_bound (hs : MeasurableSet S) (x z : Space)
    (h : ⟪x,z⟫_ℂ = ⟪z,x⟫_ℂ) : ‖current hs x z‖ ≤ ‖x‖ * ‖z‖ := by
  let a := (2:ℂ) • logEvent hs x - x
  have h₁ : (2:ℂ) * current hs x z = Complex.I * (⟪a,z⟫_ℂ - ⟪z,a⟫_ℂ) := by
    have h₂ : ⟪logEvent hs z,logEvent hs x⟫_ℂ = ⟪z,logEvent hs x⟫_ℂ := by
      simpa only [inner_conj_symm] using congrArg conj (event_cross hs x z)
    rw [current,event_cross hs x z,h₂]
    unfold a
    rw [inner_sub_left,inner_smul_left,inner_sub_right,inner_smul_right,map_ofNat,h]
    ring
  have hn : ‖a‖ = ‖x‖ := reflect_norm hs _
  have e := norm_sub_le ⟪a,z⟫_ℂ ⟪z,a⟫_ℂ
  have b := e.trans (add_le_add (norm_inner_le_norm a z) (norm_inner_le_norm z a))
  have d := congrArg norm h₁
  rw [norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_ofNat] at d
  rw [← d,hn,mul_comm ‖z‖,← two_mul] at b
  exact le_of_mul_le_mul_left b (by norm_num)

private theorem current_derivative (u : Interaction) (r : Stationary.Critical u)
    (hv : (v,y) ∈ Rate.graph u r) (hw : FibreReal v w) (hs : MeasurableSet S) (s : ℝ) :
    HasDerivAt (fun t => ⟪logEvent hs (evolve t v),logEvent hs (evolve t v)⟫_ℂ)
      (current hs (evolve s v) (evolve s (y+w))) s := by
  have ht := Rate.trajectory (Rate.graph_derivative u r hv) s
  have d := ((logEvent hs).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s ht
  apply (d.inner ℂ d).congr_deriv
  symm
  change current hs (evolve s v) (evolve s (y+w)) =
    ⟪logEvent hs (evolve s v),logEvent hs (evolve s (Complex.I • y))⟫_ℂ +
    ⟪logEvent hs (evolve s (Complex.I • y)),logEvent hs (evolve s v)⟫_ℂ
  have e : ⟪logEvent hs (evolve s v),logEvent hs (evolve s w)⟫_ℂ =
      ⟪logEvent hs (evolve s w),logEvent hs (evolve s v)⟫_ℂ := by
    rw [logEvent_evolve,logEvent_evolve,LinearIsometryEquiv.inner_map_map,
      LinearIsometryEquiv.inner_map_map]
    exact hw.event _
  rw [current,map_add,map_add,inner_add_right,inner_add_left,e,
    map_smul,map_smul,inner_smul_right,inner_smul_left,Complex.conj_I]
  ring

private theorem global_real (u : Interaction) (r : Stationary.Critical u)
    (hv : (v,y) ∈ Rate.graph u r) (hw : FibreReal v w) :
    ⟪v,y+w⟫_ℂ = ⟪y+w,v⟫_ℂ := by
  have h := hw.event MeasurableSet.univ
  rw [Rate.logEvent_univ,Rate.logEvent_univ] at h
  rw [inner_add_left,inner_add_right,Rate.graph_symmetric u r hv hv,h]


/-- Every log-clock event gives a lower bound on the residual.
The coefficient is one via the isometric reflection in the event. -/
theorem current_estimate (u : Interaction) (r : Stationary.Critical u)
    (hv : (v,y) ∈ Rate.graph u r) (hw : FibreReal v w) (hs : MeasurableSet S) (s t : ℝ) :
    |‖logEvent hs (evolve t v)‖^2 - ‖logEvent hs (evolve s v)‖^2| ≤
      ‖v‖ * ‖y+w‖ * |t-s| := by
  have b (x : ℝ) :
      ‖current hs (evolve x v) (evolve x (y+w))‖ ≤ ‖v‖ * ‖y+w‖ := by
    have h : ⟪evolve x v,evolve x (y+w)⟫_ℂ = ⟪evolve x (y+w),evolve x v⟫_ℂ := by
      rw [LinearIsometryEquiv.inner_map_map,LinearIsometryEquiv.inner_map_map]
      exact global_real u r hv hw
    simpa only [LinearIsometryEquiv.norm_map] using current_bound hs _ _ h
  have e := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (current_derivative u r hv hw hs x).hasDerivWithinAt)
    (fun x _ => b x) (mem_univ s) (mem_univ t)
  rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at e
  change ‖((‖logEvent hs (evolve t v)‖ : ℝ):ℂ)^2 -
    ((‖logEvent hs (evolve s v)‖ : ℝ):ℂ)^2‖ ≤ _ at e
  rwa [← Complex.ofReal_pow,← Complex.ofReal_pow,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs] at e

#print axioms current_estimate
end ADM.Quantum.GravJoint.Conditional
