import GowdyVolumeAccelFibre
import Mathlib.MeasureTheory.Integral.Prod

/-! # First moment as the integral of a centered distribution tail

Both integrabilities are proved equivalent. In each direction the sign
along the inner integration variable is constant.
-/
noncomputable section
namespace ADM.Gowdy.VolumeAccel
open History VolumeProp VolumeGraph VolumeRotor VolumeFlow Filter Real MeasureTheory
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 3200
set_option maxRecDepth 3300

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open ArealWindow Set

def edge (c q : ℝ) := (if c < q then (1:ℝ) else 0) - (if c < 0 then 1 else 0)

theorem edge_pos {q : ℝ} (hq : 0 ≤ q) :
    (fun c => edge c q) = (Ico 0 q).indicator (fun _ => (1:ℝ)) := by
  ext c
  by_cases hc : c < 0
  · simp [edge,hc,hc.trans_le hq,hc.not_ge,indicator]
  · simp [edge,hc,not_lt.mp hc,indicator]

theorem edge_neg {q : ℝ} (hq : q ≤ 0) :
    (fun c => edge c q) = (Ico q 0).indicator (fun _ => (-1:ℝ)) := by
  ext c
  by_cases hc : c < q
  · simp [edge,hc,hc.trans_le hq,hc.not_ge,indicator]
  · simp [edge,hc,not_lt.mp hc,indicator]
    split <;> norm_num

theorem edge_integrable (q : ℝ) : Integrable (fun c => edge c q) := by
  rcases le_total 0 q with hq|hq
  · rw [edge_pos hq,integrable_indicator_iff measurableSet_Ico]
    exact integrable_const _
  · rw [edge_neg hq,integrable_indicator_iff measurableSet_Ico]
    exact integrable_const _

theorem edge_integral (q : ℝ) : (∫ c, edge c q) = q := by
  rcases le_total 0 q with hq|hq
  · rw [edge_pos hq,integral_indicator measurableSet_Ico,setIntegral_const,
      Real.volume_real_Ico_of_le hq,smul_eq_mul,mul_one,sub_zero]
  · rw [edge_neg hq,integral_indicator measurableSet_Ico,setIntegral_const,
      Real.volume_real_Ico_of_le hq,smul_eq_mul]
    ring

theorem sign_abs {f : ℝ → ℝ} (h : (∀ x, 0 ≤ f x) ∨ (∀ x, f x ≤ 0)) :
    (∫ x, ‖f x‖) = ‖∫ x, f x‖ := by
  rcases h with h|h
  · simp_rw [Real.norm_of_nonneg (integral_nonneg h),Real.norm_of_nonneg (h _)]
  · simp_rw [Real.norm_of_nonpos (integral_nonpos h),Real.norm_of_nonpos (h _),integral_neg]

def mass (x : Kin E) (c q : ℝ) := edge c q * ‖x q‖^2

def centered (x : Kin E) (c : ℝ) := ‖right c x‖^2 - (if c < 0 then 1 else 0) * ‖x‖^2

omit [InnerProductSpace ℂ E] in
theorem mass_measurable (x : Kin E) : Measurable (Function.uncurry (mass x)) := by
  have h : Measurable (fun p : ℝ × ℝ => edge p.1 p.2) := by
    apply Measurable.sub
    · exact Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
        measurable_const measurable_const
    · exact Measurable.ite (measurableSet_lt measurable_fst measurable_const)
        measurable_const measurable_const
  exact h.mul (((Lp.stronglyMeasurable x).norm.measurable.comp measurable_snd).pow_const 2)

theorem mass_x (x : Kin E) (c : ℝ) :
    Integrable (mass x c) ∧ (∫ q, mass x c q) = centered x c := by
  have hs := (memLp_two_iff_integrable_sq_norm (Lp.memLp x).1).mp (Lp.memLp x)
  have ht := event_norm_sq MeasurableSet.univ x
  rw [event_univ,setIntegral_univ] at ht
  have he : mass x c = (Ioi c).indicator (fun q => ‖x q‖^2) -
      fun q => (if c < 0 then (1:ℝ) else 0) * ‖x q‖^2 := by
    ext q
    simp only [Pi.sub_apply,mass,edge,sub_mul]
    by_cases h : c < q <;> simp [h,indicator]
  rw [he]
  have ha := hs.indicator (measurableSet_Ioi (a := c))
  have hb := hs.const_mul (if c < 0 then (1:ℝ) else 0)
  refine ⟨ha.sub hb,?_⟩
  rw [integral_sub' ha hb,integral_indicator measurableSet_Ioi,integral_const_mul,
    centered,right,event_norm_sq,ht]

omit [InnerProductSpace ℂ E] in
theorem mass_c (x : Kin E) (q : ℝ) :
    Integrable (fun c => mass x c q) ∧ (∫ c, mass x c q) = q * ‖x q‖^2 := by
  refine ⟨(edge_integrable q).mul_const _,?_⟩
  rw [show (fun c => mass x c q) = (fun c => edge c q * ‖x q‖^2) from rfl,
    integral_mul_const,edge_integral]


#print axioms edge
#print axioms edge_pos
#print axioms edge_neg
#print axioms edge_integrable
#print axioms edge_integral
#print axioms sign_abs
#print axioms mass
#print axioms centered
#print axioms mass_measurable
#print axioms mass_x
#print axioms mass_c
end ADM.Gowdy.VolumeAccel
