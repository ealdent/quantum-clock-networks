import GravOrderedMoments

/-! Pointwise-order-positive joint stationary ADM amplitudes are exactly
mixed Gaussian–Chern laws. The mixing measure need not be a product. -/
noncomputable section
namespace ADM.Quantum.GravStationary.Ordered
open Polynomial MeasureTheory Weight
open Stationary (Critical)
open scoped NNReal
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1300000

variable (u : Interaction) (r : Critical u) {μ ν : Measure K}


def mixture (h : MixedMoments μ) : Test u →ₗ[ℂ] ℂ :=
  (integrate h).comp (universal u r)

theorem at_gaussian (p : Test u) (x : K) :
    value (universal u r p) x = gaussian u r x.2 (Real.sqrt x.1) p := by
  simp only [gaussian_eval,← Complex.ofReal_pow,Real.sq_sqrt (NNReal.coe_nonneg x.1),value]

theorem mixture_apply (h : MixedMoments μ) (p : Test u) :
    mixture u r h p = ∫ x : K, gaussian u r x.2 (Real.sqrt x.1) p ∂μ := by
  change (∫ x, value (universal u r p) x ∂μ) = _
  exact integral_congr_ae (Filter.Eventually.of_forall (at_gaussian u r p))

theorem gaussian_integrable (h : MixedMoments μ) (p : Test u) :
    Integrable (fun x : K => gaussian u r x.2 (Real.sqrt x.1) p) μ := by
  simp only [← at_gaussian]
  exact h.polynomial _

theorem mixture_normalized (h : MixedMoments μ) :
    mixture u r h (start _) = 1 ↔ IsProbabilityMeasure μ := by
  have h1 : mixture u r h (start _) = ((μ.real Set.univ : ℝ) : ℂ) := by
    rw [mixture,LinearMap.comp_apply,universal_unit]
    change (∫ x, value 1 x ∂μ) = _
    simp only [value,eval_one,integral_const,Complex.real_smul,mul_one]
  rw [h1,Complex.ofReal_eq_one,measureReal_def,ENNReal.toReal_eq_one_iff,isProbabilityMeasure_iff]

theorem mixture_joint (h : MixedMoments μ) : Joint u r (mixture u r h) :=
  (joint_iff u r).mpr ⟨integrate h,rfl⟩

theorem mixture_ordered (h : MixedMoments μ) : OrderPositive (mixture u r h) := by
  intro p hp
  rw [mixture_apply]
  let f (x : K) := gaussian u r x.2 (Real.sqrt x.1) p
  have hf (x : K) : 0 ≤ (f x).re ∧ f x = ↑(f x).re := by
    have he : OrderTest.Nonneg (f x) :=
      (gaussian_state u r x.2 (Real.sqrt x.1)).2.2.1 p hp
    obtain ⟨a,ha,e⟩ := he
    rw [e,Complex.ofReal_re]
    exact ⟨ha,rfl⟩
  refine ⟨∫ x : K, (f x).re ∂μ,integral_nonneg (fun x => (hf x).1),?_⟩
  rw [← integral_complex_ofReal]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => (hf x).2)

theorem representation (J : Test u →ₗ[ℂ] ℂ) :
    Joint u r J ∧ OrderPositive J ↔
      ∃ (μ : Measure K) (h : MixedMoments μ), mixture u r h = J := by
  constructor
  · rintro ⟨hj,hp⟩
    obtain ⟨μ,h,he⟩ := (ordered u r hj hp).represent
    exact ⟨μ,h,by rw [mixture,he,reconstruct u r hj]⟩
  rintro ⟨μ,h,rfl⟩
  exact ⟨mixture_joint u r h,mixture_ordered u r h⟩

theorem states (J : Test u →ₗ[ℂ] ℂ) :
    Joint u r J ∧ OrderPositive J ∧ J (start _) = 1 ↔
      ∃ (μ : Measure K), IsProbabilityMeasure μ ∧ MixedMoments μ ∧
        ∀ p : Test u, J p = ∫ x : K, gaussian u r x.2 (Real.sqrt x.1) p ∂μ := by
  constructor
  · rintro ⟨hj,hp,h1⟩
    obtain ⟨μ,h,rfl⟩ := (representation u r J).mp ⟨hj,hp⟩
    exact ⟨μ,(mixture_normalized u r h).mp h1,h,mixture_apply u r h⟩
  rintro ⟨μ,hμ,h,he⟩
  have hJ : J = mixture u r h := LinearMap.ext fun p =>
    (he p).trans (mixture_apply u r h p).symm
  rw [hJ]
  exact ⟨mixture_joint u r h,mixture_ordered u r h,(mixture_normalized u r h).mpr hμ⟩

theorem mixture_eq_iff (h : MixedMoments μ) (k : MixedMoments ν) :
    mixture u r h = mixture u r k ↔ ∀ m j : ℕ,
      (∫ x : K, x.2^j * (x.1:ℝ)^m ∂μ) = ∫ x : K, x.2^j * (x.1:ℝ)^m ∂ν := by
  rw [← integrate_eq_iff h k]
  constructor
  · intro he
    ext1 p
    obtain ⟨b,rfl⟩ := universal_surj u r p
    exact LinearMap.congr_fun he b
  · intro he
    rw [mixture,mixture,he]

#print axioms mixture_apply
#print axioms gaussian_integrable
#print axioms representation
#print axioms states
#print axioms mixture_eq_iff
end ADM.Quantum.GravStationary.Ordered
