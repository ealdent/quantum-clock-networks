import OscillatorMixSign

/-! # Stationary ADM variance laws, bounded responses and ground selection -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator.Mix
open TorusSpace Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology NNReal
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2200


variable {κ : ℝ} {μ : Measure ℝ≥0} [IsProbabilityMeasure μ]

theorem continuous_line (hk : 0 ≤ κ) (f g : R) :
    Continuous (fun t : ℝ => char κ μ (t • f) (t • g)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  refine tendsto_integral_filter_of_dominated_convergence (μ:=μ)
    (F:=fun x : ℝ => fun s : ℝ≥0 => chi κ s (x • f) (x • g))
    (f:=fun s : ℝ≥0 => chi κ s (t • f) (t • g)) (fun _ => 1)
    (Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x =>
      Eventually.of_forall fun s => ?_) (integrable_const _) (Eventually.of_forall fun s => ?_)
  · exact (show Continuous (fun s : ℝ≥0 => chi κ s (x • f) (x • g)) by
      unfold chi; fun_prop).aestronglyMeasurable
  · have e := tilt_nonpos hk s 0 0 (x • f) (x • g)
    simp only [tilt,symp,B_zero_left,sub_self,mul_zero,zero_div,sub_zero,zero_sub] at e
    change ‖chi κ s (x • f) (x • g)‖ ≤ 1
    rw [chi,Complex.norm_exp,Real.exp_le_one_iff,neg_mul,neg_div]
    exact e
  · exact (chi_line κ s f g).continuousAt

theorem selected_law (d : Defined κ μ) (h : Valid κ μ) (k : Moments.HasMoments μ)
    (hm : Moments.variance (Moments.mixture k) = floorVariance (Real.sqrt κ)) :
    ∀ᵐ s : ℝ≥0 ∂μ, (s:ℝ) = floorVariance (Real.sqrt κ) := by
  obtain ⟨_,hs⟩ := (classification _ _).mp ⟨d,h⟩
  have h1 : Integrable (fun s : ℝ≥0 => (s:ℝ)) μ := by simpa using k 1
  have he : (∫ s : ℝ≥0, (s:ℝ)-floorVariance (Real.sqrt κ) ∂μ) = 0 := by
    rw [integral_sub h1 (integrable_const _),integral_const,measureReal_def,measure_univ,
      ENNReal.toReal_one,one_smul,←Moments.variance_mixture k,hm,sub_self]
  have ha := (integral_eq_zero_iff_of_nonneg_ae
    (show 0 ≤ᵐ[μ] (fun s : ℝ≥0 => (s:ℝ)-floorVariance (Real.sqrt κ)) from
      hs.mono fun _ he => sub_nonneg.mpr he)
    (h1.sub (integrable_const _))).mp he
  exact ha.mono fun _ he => sub_eq_zero.mp he

theorem selected_mixture (d : Defined κ μ) (h : Valid κ μ) (k : Moments.HasMoments μ)
    (hm : Moments.variance (Moments.mixture k) = floorVariance (Real.sqrt κ)) :
    Moments.mixture k = Variance.moment (amp (Real.sqrt κ)) := by
  apply LinearMap.ext
  intro p
  rw [Moments.mixture_apply]
  have he : (∫ s : ℝ≥0, Variance.moment (Real.sqrt s) p ∂μ) =
      ∫ _ : ℝ≥0, Variance.moment (amp (Real.sqrt κ)) p ∂μ := by
    apply integral_congr_ae
    filter_upwards [selected_law d h k hm] with s hs
    rw [hs,amp]
  rw [he,integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]

#print axioms continuous_line
#print axioms selected_law
#print axioms selected_mixture
end ADM.Quantum.HalfFock.Oscillator.Mix

namespace ADM.Quantum.Stationary.Response
open HalfFock HalfFock.Oscillator MeasureTheory
open scoped NNReal
variable {μ : Measure ℝ≥0} [IsProbabilityMeasure μ]

/-- Ground positivity selects a single Gaussian even if the original
moment functional is only given by a chosen variance mixture. -/
theorem ground_mixture (u : Interaction) (r : Critical u) (k : Moments.HasMoments μ)
    {A E : Type} [AddCommGroup A] [Module ℂ A]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (F : Pair A E) {G : Module.End ℂ A} {κ : ℝ} (hi : F.Implements κ G)
    (hp : F.Nonnegative G) (hv : Mix.Valid κ μ)
    (hm : Moments.variance (Moments.mixture k) = ‖F.q‖^2) :
    (Moments.mixture k).comp (surface u r) = gaussian u r (amp (Real.sqrt κ)) := by
  have hk := hi.stationary.positive
  have he := (hi.ground hp (Real.sqrt_pos.mpr hk) (Real.sq_sqrt hk.le)).1
  rw [Mix.selected_mixture (Mix.defined hk.le) hv k (hm.trans he)]
  rfl

#print axioms ground_mixture
end ADM.Quantum.Stationary.Response
