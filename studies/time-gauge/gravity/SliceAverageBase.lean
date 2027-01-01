import SliceFormBase

/-! # Short-time averaging in the actual generator domain -/
noncomputable section
namespace ADM.Slice.GroupLaw
open Filter Set MeasureTheory Pair
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1000000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {U : ℝ → Op E} {c δ : ℝ}

omit [CompleteSpace E] in
theorem avg_orbit_cont (hu : GroupLaw U) (x : E) : Continuous (fun s => U s x) :=
  hu.joint.comp (continuous_id.prodMk continuous_const)

omit [CompleteSpace E] in
theorem avg_orbit_norm (hu : GroupLaw U) (s : ℝ) (x : E) : ‖U s x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) (U s x), hu.inner, ← norm_eq_sqrt_re_inner]

def avg (hu : GroupLaw U) (x : E) (δ : ℝ) : ↥(domain U) :=
  ⟨orbitAverage U x δ, ⟨_,orbitAverage_deriv U hu.joint hu.add x δ 0⟩⟩

@[simp] theorem avg_val (hu : GroupLaw U) (x : E) (δ : ℝ) :
    (hu.avg x δ).val = orbitAverage U x δ := rfl

theorem energy_avg_formula (hu : GroupLaw U) (x : E) (δ : ℝ) :
    energy U (hu.avg x δ) = δ⁻¹ • (Complex.I • (U δ x - x)) := by
  have hv : velocity U (hu.avg x δ) = δ⁻¹ • (U (0+δ) x - U 0 x) :=
    (domain_deriv (hu.avg x δ)).unique (orbitAverage_deriv U hu.joint hu.add x δ 0)
  rw [energy_eq, hv, zero_add, hu.zero, ContinuousLinearMap.one_apply, smul_comm]

/-- On a differentiable input the average commutes with the unbounded generator. -/
theorem energy_avg (hu : GroupLaw U) (x : ↥(domain U)) (δ : ℝ) :
    energy U (hu.avg x.val δ) = orbitAverage U (energy U x) δ := by
  have hd (s : ℝ) :
      HasDerivAt (fun r => Complex.I • U r x.val) (U s (energy U x)) s := by
    simpa only [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul] using
      (hu.orbit_deriv x s).fun_const_smul Complex.I
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    ((hu.avg_orbit_cont (energy U x)).intervalIntegrable 0 δ)
  rw [hu.energy_avg_formula, orbitAverage, h, hu.zero, ContinuousLinearMap.one_apply, smul_sub]

theorem energy_avg_tendsto (hu : GroupLaw U) (x : ↥(domain U)) :
    Tendsto (fun δ => energy U (hu.avg x.val δ)) (𝓝[>] 0) (𝓝 (energy U x)) := by
  simp_rw [hu.energy_avg x]
  exact orbitAverage_tendsto U hu.joint hu.zero _

omit [CompleteSpace E] in
theorem orbitAverage_sub (hu : GroupLaw U) (x y : E) (δ : ℝ) :
    orbitAverage U (x-y) δ = orbitAverage U x δ - orbitAverage U y δ := by
  simp only [orbitAverage, map_sub, intervalIntegral.integral_sub
    ((hu.avg_orbit_cont x).intervalIntegrable 0 δ) ((hu.avg_orbit_cont y).intervalIntegrable 0 δ),
    smul_sub]

omit [CompleteSpace E] in
theorem orbitAverage_norm (hu : GroupLaw U) (x : E) (δ : ℝ) :
    ‖orbitAverage U x δ‖ ≤ ‖x‖ := by
  by_cases hδ : δ = 0
  · simp [hδ, orbitAverage]
  rw [orbitAverage, norm_smul, Real.norm_eq_abs, abs_inv]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := δ) (fun s _ => (hu.avg_orbit_norm s x).le)
  rw [sub_zero] at h
  exact (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (abs_nonneg δ))).trans_eq
    (by rw [mul_comm ‖x‖, inv_mul_cancel_left₀ (abs_ne_zero.mpr hδ)])

omit [CompleteSpace E] in
theorem orbitAverage_continuous (hu : GroupLaw U) (δ : ℝ) :
    Continuous (fun x => orbitAverage U x δ) := by
  apply LipschitzWith.continuous (K := 1)
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [dist_eq_norm, dist_eq_norm, ← hu.orbitAverage_sub, NNReal.coe_one, one_mul]
  exact hu.orbitAverage_norm _ _

theorem energy_avg_continuous (hu : GroupLaw U) (δ : ℝ) :
    Continuous (fun x => energy U (hu.avg x δ)) := by
  simp_rw [hu.energy_avg_formula]
  exact continuous_const.smul (continuous_const.smul ((U δ).continuous.sub continuous_id))

#print axioms energy_avg_formula
#print axioms energy_avg
#print axioms energy_avg_tendsto
#print axioms orbitAverage_continuous

end ADM.Slice.GroupLaw
