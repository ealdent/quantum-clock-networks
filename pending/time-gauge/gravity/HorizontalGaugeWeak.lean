import HorizontalGaugeGradient
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! # An infinitesimal test on small cylinder domains

A weighted integration-by-parts identity at one state suffices. The
only differentiations needed are individual smooth finite tests and
their products with one fixed low observable. No measurable flow,
invariance of the operator domain or differentiability of a recovered
tail functional is used. -/
noncomputable section
namespace ADM.MovingGauge.Horizontal
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
open MeasureTheory Angular
namespace Tail

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [SigmaFinite μ]

/-- The measure here is the test state's Born law. Tests may be
indexed by an arbitrary π-system generating the observations modulo
null sets. Their derivatives are ordinary scalar functions. -/
structure Screens (μ : Measure Ω) where
  sets : Set (Set Ω)
  stable : IsPiSystem sets
  univ : Set.univ ∈ sets
  events : ∀ s ∈ sets, MeasurableSet s
  total : ∀ t : Set Ω, MeasurableSet t → ∃ s, @MeasurableSet Ω
    (MeasurableSpace.generateFrom sets) s ∧ t =ᵐ[μ] s
  test : ↥sets → ℕ → Ω → ℝ
  d : ↥sets → ℕ → Ω → ℝ
  measurable : ∀ s n, Measurable (test s n)
  bounded : ∀ s n z, |test s n z| ≤ 1
  limit : ∀ s, ∀ᵐ z ∂μ, Tendsto (fun n => test s n z) atTop
    (𝓝 (s.val.indicator (fun _ => (1:ℝ)) z))
  integrable : ∀ s n, Integrable (d s n) μ
  cheap : ∀ s, Tendsto (fun n => ∫ z, |d s n z| ∂μ) atTop (𝓝 0)

namespace Screens
variable (D : Screens μ)
include D

theorem detect {f : Ω → ℝ} (hi : Integrable f μ)
    (he : ∀ s ∈ D.sets, ∫ z in s, f z ∂μ = 0) :
    f =ᵐ[μ] 0 := by
  have hgen := MeasurableSpace.generateFrom_le D.events
  have ht (s : Set Ω) (hs : @MeasurableSet Ω (MeasurableSpace.generateFrom D.sets) s) :
      ∫ z in s, f z ∂μ = 0 := by
    induction s, hs using MeasurableSpace.induction_on_inter rfl D.stable with
    | empty => simp
    | basic t h => exact he t h
    | compl t h ih =>
      rw [setIntegral_compl (hgen _ h) hi,ih,sub_zero]
      simpa using he _ D.univ
    | iUnion a hp hm ih =>
      rw [integral_iUnion (fun i => hgen _ (hm i)) hp hi.integrableOn]
      simp only [ih,tsum_zero]
  refine ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite
    (fun _ _ _ => hi.integrableOn) (fun s hs _ => ?_)
  obtain ⟨t,hm,ht'⟩ := D.total s hs
  exact (setIntegral_congr_set ht').trans (ht t hm)

theorem vanish {f : Ω → ℝ} (hi : Integrable f μ)
    (he : ∀ s, Tendsto (fun n => ∫ z, D.test s n z * f z ∂μ) atTop (𝓝 0)) :
    f =ᵐ[μ] 0 := by
  apply D.detect hi
  intro s hs
  let t : ↥D.sets := ⟨s,hs⟩
  have ht : Tendsto (fun n => ∫ z, D.test t n z * f z ∂μ) atTop
      (𝓝 (∫ z, s.indicator f z ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun z => |f z|)
      (fun n => (D.measurable t n).aestronglyMeasurable.mul hi.aestronglyMeasurable)
      hi.abs
    · exact fun n => Eventually.of_forall fun z => by
        rw [Pi.mul_apply,Real.norm_eq_abs,abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (D.bounded _ _ _)
    filter_upwards [D.limit t] with z hz
    by_cases hm : z ∈ s
    · simpa [t,hm] using hz.mul_const (f z)
    · simpa [t,hm] using hz.mul_const (f z)
  rw [integral_indicator (D.events _ hs)] at ht
  exact tendsto_nhds_unique ht (he t)

/-- Two ordinary weak identities, first at the test and then at
the product of the test and F. w is the real functional from the
generator on the fixed state. δ is the proposed velocity of F. -/
theorem freeze {w F δ : Ω → ℝ} {C : ℝ}
    (hw : Integrable w μ) (hd : Integrable δ μ) (hf : Measurable F)
    (hb : ∀ z, |F z| ≤ C)
    (h0 : ∀ s n, (∫ z, D.test s n z * w z ∂μ) = ∫ z, D.d s n z ∂μ)
    (h1 : ∀ s n, (∫ z, D.test s n z * F z * w z ∂μ) =
      (∫ z, D.test s n z * δ z ∂μ) + ∫ z, D.d s n z * F z ∂μ) :
    δ =ᵐ[μ] 0 := by
  have h : w =ᵐ[μ] 0 := by
    apply D.vanish hw
    intro s
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    refine squeeze_zero (fun _ => abs_nonneg _) (fun n => ?_) (D.cheap s)
    rw [h0]
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (D.d s n) (μ:=μ)
  apply D.vanish hd
  intro s
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  have hc := (D.cheap s).mul_const C
  rw [zero_mul] at hc
  refine squeeze_zero (fun _ => abs_nonneg _) (fun n => ?_) hc
  have hz : (∫ z, D.test s n z * F z * w z ∂μ) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [h] with z he
    rw [he]
    simp
  rw [h1] at hz
  have hi : Integrable (fun z => D.d s n z * F z) μ := by
    simpa only [mul_comm] using (D.integrable s n).bdd_mul' hf.aestronglyMeasurable
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hb z)
  rw [eq_neg_of_add_eq_zero_left hz,abs_neg,← integral_mul_const]
  exact (abs_integral_le_integral_abs).trans (integral_mono hi.abs
    ((D.integrable s n).abs.mul_const C) fun z => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hb z) (abs_nonneg _))

end Screens
#print axioms Screens.detect
#print axioms Screens.vanish
#print axioms Screens.freeze
end Tail
end ADM.MovingGauge.Horizontal
