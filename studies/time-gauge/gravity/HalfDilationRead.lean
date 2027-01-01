import HalfDilationAction
import ClockEffect

/-! # Sharp covariant log-variance measurements
Our sign convention translates a wave to x ↦ ψ(x+s). Its measured
log variance thus moves by −s. Even one fixed threshold distinguishes
every parameter value in the evolved unit state by its probability.
-/
noncomputable section
namespace ADM.Quantum.HalfFock.Dilation
open MeasureTheory Set Filter Cone.KG.Observe.Measurement
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 235000

variable {S T : Set ℝ}

def sharp (hs : MeasurableSet S) : H →L[ℂ] H := project volume hs

theorem sharp_ae (hs : MeasurableSet S) (v : H) :
    ⇑(sharp hs v) =ᵐ[volume] S.indicator ⇑v := restrict_ae hs v

theorem sharp_univ (v : H) : sharp MeasurableSet.univ v = v := project_all v

theorem sharp_selfAdjoint (hs : MeasurableSet S) : IsSelfAdjoint (sharp hs) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro v w
  simp only [ContinuousLinearMap.coe_coe,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [sharp_ae hs v,sharp_ae hs w] with x hv hw
  by_cases hx : x ∈ S <;> simp [hv,hw,hx]

theorem sharp_inter (hs : MeasurableSet S) (ht : MeasurableSet T) (v : H) :
    sharp hs (sharp ht v) = sharp (hs.inter ht) v := by
  apply Lp.ext
  filter_upwards [sharp_ae hs (sharp ht v),sharp_ae ht v,sharp_ae (hs.inter ht) v]
    with x h k e
  by_cases hx : x ∈ S <;> by_cases hy : x ∈ T <;> simp [h,k,e,hx,hy]

theorem sharp_countable (a : ℕ → Set ℝ) (ha : ∀ i, MeasurableSet (a i))
    (hd : Pairwise (Function.onFun Disjoint a)) (v w : H) :
    HasSum (fun i => ⟪v,sharp (ha i) w⟫_ℂ) ⟪v,sharp (MeasurableSet.iUnion ha) w⟫_ℂ := by
  simp_rw [sharp,project_inner]
  exact hasSum_integral_iUnion ha hd (L2.integrable_inner (𝕜:=ℂ) v w).integrableOn

theorem sharp_covariant (s : ℝ) (hs : MeasurableSet S) (v : H) :
    sharp hs (U s v) =
      U s (sharp (hs.preimage (measurable_id.sub (measurable_const (a:=s)))) v) := by
  let ht := hs.preimage (measurable_id.sub (measurable_const (a:=s)))
  apply Lp.ext
  filter_upwards [sharp_ae hs (U s v),U_ae s v,U_ae s (sharp ht v),
    Gowdy.Weyl.shift_ae (-s) (sharp_ae ht v)] with x h k e a
  simp only [sub_neg_eq_add] at a
  rw [h,e,a]
  by_cases hx : x ∈ S <;> simp [hx,k]

def tail (r : ℝ) := sharp (measurableSet_Ioi (a:=r))

theorem tail_covariant (s r : ℝ) (v : H) :
    tail r (U s v) = U s (tail (r+s) v) := by
  have h : ((fun x : ℝ => x-s) ⁻¹' Ioi r) = Ioi (r+s) := by
    ext x
    change r < x-s ↔ r+s < x
    exact lt_sub_iff_add_lt
  unfold tail
  rw [sharp_covariant]
  have eq {A B : Set ℝ} (e : A = B) (hA : MeasurableSet A) (hB : MeasurableSet B) :
      sharp hA = sharp hB := by subst B; rfl
  exact congrArg (U s) (congrArg (fun L : H →L[ℂ] H => L v) (eq h _ _))

theorem unit_tail (r : ℝ) : ‖tail r (J 1)‖^2 = Real.exp (-Real.exp r) := by
  have hr : Real.exp '' Ioi r = Ioi (Real.exp r) := by
    ext t
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact Real.exp_lt_exp.mpr hx
    · intro ht
      have hp : 0 < t := (Real.exp_pos r).trans ht
      refine ⟨Real.log t,Real.exp_lt_exp.mp ?_,Real.exp_log hp⟩
      rwa [Real.exp_log hp]
  have hi := integral_image_eq_integral_abs_deriv_smul (measurableSet_Ioi (a:=r))
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn
    (fun x => Real.exp (-x))
  rw [hr,integral_exp_neg_Ioi] at hi
  rw [tail,sharp,project_square,hi]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (J_ae 1)] with x he
  rw [he,raw,Polynomial.eval_one,mul_one,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    weight,amp_square,neg_one_mul,abs_of_pos (Real.exp_pos _),smul_eq_mul]

theorem probability (s r : ℝ) :
    ‖tail r (U s (J 1))‖^2 = Real.exp (-Real.exp (r+s)) := by
  rw [tail_covariant,LinearIsometryEquiv.norm_map,unit_tail]

theorem distinguish (r : ℝ) :
    StrictAnti (fun s : ℝ => ‖tail r (U s (J 1))‖^2) := by
  intro s t h
  simp only [probability,Real.exp_lt_exp,neg_lt_neg_iff]
  exact add_lt_add_left h r

theorem readout (r s : ℝ) :
    Real.log (-Real.log (‖tail r (U s (J 1))‖^2)) - r = s := by
  rw [probability,Real.log_exp,neg_neg,Real.log_exp,add_sub_cancel_left]

#print axioms sharp_inter
#print axioms sharp_selfAdjoint
#print axioms sharp_countable
#print axioms sharp_covariant
#print axioms probability
#print axioms distinguish
#print axioms readout
end ADM.Quantum.HalfFock.Dilation
