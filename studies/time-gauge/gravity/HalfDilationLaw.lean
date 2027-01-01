import HalfDilationWeight

/-! # Positive variance with its exponential probability measure
The ambient measurable line is used for convenience. Its nonpositive
half has zero measure, and every positive open interval has positive mass.
-/
noncomputable section
namespace ADM.Quantum.HalfFock.Dilation
open MeasureTheory Set Filter
open scoped Topology ENNReal
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 235000

def density (t : ℝ) := ENNReal.ofReal (Real.exp (-t))
def μ : Measure ℝ := (volume.restrict (Ioi 0)).withDensity density

theorem measurable_density : Measurable density := by unfold density; fun_prop

theorem law_ae {p : ℝ → Prop} :
    (∀ᵐ t ∂μ, p t) ↔ ∀ᵐ t ∂(volume.restrict (Ioi (0:ℝ))), p t := by
  rw [μ,ae_withDensity_iff measurable_density]
  simp only [density,(ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne',ne_eq,not_false_eq_true,
    true_implies]

theorem law_pos : ∀ᵐ t ∂μ, 0 < t := law_ae.mpr (ae_restrict_mem measurableSet_Ioi)

instance law_diffuse : NoAtoms μ := by
  constructor
  intro x
  exact withDensity_absolutelyContinuous _ _ (measure_singleton x)

theorem law_interval {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : 0 < μ (Ioo a b) := by
  by_contra! he
  have h := law_ae.mp (ae_iff.mpr (show μ {x | ¬ x ∉ Ioo a b} = 0 by
    simpa only [not_not] using nonpos_iff_eq_zero.mp he) : ∀ᵐ x ∂μ, x ∉ Ioo a b)
  rw [ae_iff] at h
  simp only [not_not] at h
  have hs : Ioo a b ⊆ Ioi (0:ℝ) := fun _ hx => ha.trans_lt hx.1
  change (volume.restrict (Ioi (0:ℝ))) (Ioo a b) = 0 at h
  rw [Measure.restrict_apply measurableSet_Ioo,inter_eq_self_of_subset_left hs,
    Real.volume_Ioo] at h
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' h

instance law_probability : IsProbabilityMeasure μ := by
  constructor
  rw [μ,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  have h : Integrable (fun x:ℝ => Real.exp (-x)) (volume.restrict (Ioi (0:ℝ))) := integrableOn_exp_neg_Ioi 0
  unfold density
  rw [← ofReal_integral_eq_lintegral_ofReal h
      (Eventually.of_forall fun x => (Real.exp_pos _).le),
    integral_exp_neg_Ioi_zero,ENNReal.ofReal_one]

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem law_integrable (f : ℝ → E) :
    Integrable f μ ↔ Integrable (fun x => weight x ^ 2 • f (Real.exp x)) := by
  rw [μ,integrable_withDensity_iff_integrable_smul' measurable_density
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine (exp_integrable (fun t => (density t).toReal • f t)).trans ?_
  simp only [weight,amp_square,neg_one_mul,density,ENNReal.toReal_ofReal (Real.exp_pos _).le,
    mul_smul]

theorem law_integral (f : ℝ → E) :
    (∫ t, f t ∂μ) = ∫ x, weight x ^ 2 • f (Real.exp x) := by
  rw [μ,integral_withDensity_eq_integral_toReal_smul measurable_density
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),exp_integral]
  simp only [weight,amp_square,neg_one_mul,density,ENNReal.toReal_ofReal (Real.exp_pos _).le,
    mul_smul]
end

theorem exp_ae_eq (f g : ℝ → ℂ) :
    f =ᵐ[μ] g ↔ (fun x => f (Real.exp x)) =ᵐ[volume] fun x => g (Real.exp x) := by
  let r := fun t => ‖f t - g t‖
  let q := fun x => weight x ^ 2 • r (Real.exp x)
  have hr : 0 ≤ r := fun _ => norm_nonneg _
  have hq : 0 ≤ q := fun _ => mul_nonneg (sq_nonneg _) (norm_nonneg _)
  have hk : Integrable r μ ↔ Integrable q := law_integrable r
  have hi : (∫ t, r t ∂μ) = ∫ x, q x := law_integral r
  have hm : f =ᵐ[μ] g ↔ r =ᵐ[μ] 0 := by
    simp only [EventuallyEq,r,Pi.zero_apply,norm_eq_zero,sub_eq_zero]
  have hp : ((fun x => f (Real.exp x)) =ᵐ[volume] fun x => g (Real.exp x)) ↔ q =ᵐ[volume] 0 := by
    have hn (x) : weight x ^ 2 ≠ 0 := pow_ne_zero _ (amp_pos _ _).ne'
    simp only [EventuallyEq,q,Pi.zero_apply,smul_eq_mul,mul_eq_zero,hn,false_or,
      r,norm_eq_zero,sub_eq_zero]
  rw [hm,hp]
  constructor
  · intro h
    have e := (integrable_zero ℝ ℝ μ).congr h.symm
    rw [← integral_eq_zero_iff_of_nonneg hq (hk.mp e),← hi]
    exact (integral_eq_zero_iff_of_nonneg hr e).mpr h
  · intro h
    have e := (integrable_zero ℝ ℝ volume).congr h.symm
    rw [← integral_eq_zero_iff_of_nonneg hr (hk.mpr e),hi]
    exact (integral_eq_zero_iff_of_nonneg hq e).mpr h

#print axioms law_interval
#print axioms law_probability
#print axioms law_integral
#print axioms exp_ae_eq
end ADM.Quantum.HalfFock.Dilation
