import SliceContactBound
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Time derivatives of Bochner means with shrinking interaction sets -/
noncomputable section
namespace ADM.Slice
open Filter Set MeasureTheory
open scoped Topology

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
  {R : ℝ → α → A} {Y : ℝ → A} {t C : ℝ}

/-- Cubic exceptional volume at a single time. The density need only be
integrable there. Its square is required integrable at nearby distinct times.
Time regularity will be imposed on the integral alone. -/
structure ContactAt (μ : Measure α) (R : ℝ → α → A) (Y : ℝ → A) (t C : ℝ) : Prop where
  mean : ∀ᶠ s in 𝓝 t, Integrable (R s) μ ∧ Y s = ∫ x, R s x ∂μ
  square : ∀ᶠ s in 𝓝[≠] t, Integrable (fun x => ‖R s x‖^2) μ
  cone : ∀ᶠ s in 𝓝[≠] t, ContactSets μ μ (R t) (R s) (C * |s - t|^3)

namespace ContactAt

/-- Two powers of the time separation pay for the squared difference quotient.
The third remains in front of the squared L² norm. -/
theorem slope_bound (hc : ContactAt μ R Y t C) :
    ∀ᶠ s in 𝓝[≠] t, ‖slope (fun r => Y t * Y r - Y r * Y t) t s‖^2 ≤
      ((2 * (∫ x, ‖R t x‖ ∂μ))^2 * |C|) * (|s - t| * ∫ x, ‖R s x‖^2 ∂μ) := by
  obtain ⟨hf,he⟩ := hc.mean.self_of_nhds
  filter_upwards [self_mem_nhdsWithin,hc.mean.filter_mono nhdsWithin_le_nhds,
    hc.square,hc.cone] with s hs hi h₂ hn
  have hne : s ≠ t := hs
  have hn' : ContactSets μ μ (R t) (R s) (|C| * |s - t|^3) := by
    filter_upwards [hn] with x hx
    obtain ⟨D,hd,hm,hy⟩ := hx
    exact ⟨D,hd,hm.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)),hy⟩
  have hb := hn'.bound_sq (by positivity) hf hi.1 h₂
  rw [← he,← hi.2] at hb
  rw [slope_def_module,sub_self,sub_zero,norm_smul,Real.norm_eq_abs,abs_inv,
    mul_pow,inv_pow,inv_mul_le_iff₀ (pow_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) 2)]
  exact hb.trans_eq (by ring)

/-- Every lower estimate strictly below the squared commutator norm transfers
to the scaled density cost eventually, on both sides of the launch time. -/
theorem quantitative (hc : ContactAt μ R Y t C) (hy : DifferentiableAt ℝ Y t)
    {b : ℝ} (hb : b < ‖Y t * deriv Y t - deriv Y t * Y t‖^2) :
    ∀ᶠ s in 𝓝[≠] t, b <
      ((2 * (∫ x, ‖R t x‖ ∂μ))^2 * |C|) * (|s - t| * ∫ x, ‖R s x‖^2 ∂μ) := by
  have hd := (hy.hasDerivAt.const_mul (Y t)).sub (hy.hasDerivAt.mul_const (Y t))
  have hl := (hasDerivAt_iff_tendsto_slope.mp hd).norm.pow 2
  filter_upwards [hl.eventually (lt_mem_nhds hb), hc.slope_bound] with s hs hu
  exact hs.trans_le hu

/-- Noncommutation forces a pointwise inverse-distance divergence in the
squared L² norm on the entire punctured neighborhood. -/
theorem blowup (hc : ContactAt μ R Y t C) (hy : DifferentiableAt ℝ Y t)
    (hn : ¬ Commute (Y t) (deriv Y t)) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ s in 𝓝[≠] t, b ≤ |s - t| * ∫ x, ‖R s x‖^2 ∂μ := by
  let L := ‖Y t * deriv Y t - deriv Y t * Y t‖^2
  let K := (2 * (∫ x, ‖R t x‖ ∂μ))^2 * |C|
  have hL : 0 < L := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hn))
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨(L / 2) / (K + 1),by positivity,?_⟩
  filter_upwards [hc.quantitative hy (half_lt_self hL)] with s hs
  rw [div_le_iff₀' (by positivity : 0 < K + 1)]
  exact hs.le.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (mul_nonneg (abs_nonneg _) (integral_nonneg fun _ => sq_nonneg _)))

/-- A subcritical subsequence of times suffices. -/
theorem frequent (hc : ContactAt μ R Y t C) (hy : DifferentiableAt ℝ Y t)
    (hb : ∀ b : ℝ, 0 < b → ∃ᶠ s in 𝓝[≠] t, |s - t| * (∫ x, ‖R s x‖^2 ∂μ) < b) :
    Commute (Y t) (deriv Y t) := by
  by_contra hn
  obtain ⟨b,hb',hu⟩ := hc.blowup hy hn
  exact (hb b hb') (hu.mono fun _ hs => not_lt.mpr hs)

theorem commutes (hc : ContactAt μ R Y t C) (hy : DifferentiableAt ℝ Y t)
    (hb : Tendsto (fun s => |s - t| * ∫ x, ‖R s x‖^2 ∂μ) (𝓝[≠] t) (𝓝 0)) :
    Commute (Y t) (deriv Y t) :=
  hc.frequent hy fun _ h => (hb.eventually (gt_mem_nhds h)).frequently

theorem bounded (hc : ContactAt μ R Y t C) (hy : DifferentiableAt ℝ Y t)
    {M : ℝ} (hb : ∀ᶠ s in 𝓝[≠] t, (∫ x, ‖R s x‖^2 ∂μ) ≤ M) :
    Commute (Y t) (deriv Y t) := by
  apply hc.commutes hy
  have ht : Tendsto (fun s : ℝ => s) (𝓝[≠] t) (𝓝 t) := nhdsWithin_le_nhds
  have hm : Tendsto (fun s : ℝ => |s - t| * M) (𝓝[≠] t) (𝓝 0) := by
    simpa using ((ht.sub_const t).abs.mul_const M)
  exact squeeze_zero' (Eventually.of_forall fun _ =>
    mul_nonneg (abs_nonneg _) (integral_nonneg fun _ => sq_nonneg _))
    (hb.mono fun _ h => mul_le_mul_of_nonneg_left h (abs_nonneg _)) hm

/-- Even finite time integral of the spatial squared norm suffices.
The interval can approach the reference time from just one side. -/
theorem interval (hc : ContactAt μ R Y t C) (hy : DifferentiableAt ℝ Y t)
    {u v : ℝ} (hne : u ≠ v) (ht : t ∈ uIcc u v)
    (hi : IntervalIntegrable (fun s => ∫ x, ‖R s x‖^2 ∂μ) volume u v) :
    Commute (Y t) (deriv Y t) := by
  by_contra hn
  obtain ⟨b,hb,hl⟩ := hc.blowup hy hn
  refine not_intervalIntegrable_of_sub_inv_isBigO_punctured ?_ hne ht hi
  refine Asymptotics.isBigO_iff.mpr ⟨b⁻¹,?_⟩
  filter_upwards [self_mem_nhdsWithin,hl] with s hs hu
  have hst : s ≠ t := hs
  rw [Real.norm_eq_abs,abs_inv,Real.norm_eq_abs,le_inv_mul_iff₀ hb,
    ← div_eq_mul_inv,div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hst)),mul_comm]
  exact hu.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (abs_nonneg _))

/-- Across a single family of densities, noncommuting contact times are
countable. Indeed each must be isolated even on the right in a sufficiently
large integer sublevel of the spatial squared norm. -/
theorem countable (μ : Measure α) [IsFiniteMeasure μ] (R : ℝ → α → A) (Y : ℝ → A) :
    {t | DifferentiableAt ℝ Y t ∧ (∃ C, ContactAt μ R Y t C) ∧
      ¬ Commute (Y t) (deriv Y t)}.Countable := by
  let S (n : ℕ) := {s | (∫ x, ‖R s x‖^2 ∂μ) ≤ (n : ℝ)}
  have hc : ∀ n : ℕ, {t ∈ S n | 𝓝[S n ∩ Ioi t] t = ⊥}.Countable :=
    fun _ => countable_setOf_isolated_right_within
  refine (countable_iUnion hc).mono ?_
  rintro t ⟨hy,⟨C,hc⟩,hn⟩
  obtain ⟨n,hN⟩ := exists_nat_gt (∫ x, ‖R t x‖^2 ∂μ)
  refine mem_iUnion.mpr ⟨n,hN.le,?_⟩
  obtain ⟨b,hb,hl⟩ := hc.blowup hy hn
  have hsub : 𝓝[S n ∩ Ioi t] t ≤ 𝓝[≠] t :=
    nhdsWithin_mono _ (fun s hs => (show t < s from hs.2).ne')
  have ht : Tendsto (fun s : ℝ => s) (𝓝[≠] t) (𝓝 t) := nhdsWithin_le_nhds
  have hm : Tendsto (fun s : ℝ => |s - t| * (n:ℝ)) (𝓝[≠] t) (𝓝 0) := by
    simpa using ((ht.sub_const t).abs.mul_const (n:ℝ))
  rw [← empty_mem_iff_bot]
  show ∀ᶠ s in 𝓝[S n ∩ Ioi t] t, s ∈ (∅ : Set ℝ)
  filter_upwards [self_mem_nhdsWithin,hl.filter_mono hsub,
    (hm.eventually (gt_mem_nhds hb)).filter_mono hsub] with s hs hl' hm'
  exact (not_lt_of_ge (hl'.trans (mul_le_mul_of_nonneg_left hs.1 (abs_nonneg _))) hm').elim

/-- A continuously differentiable mean commutes with its derivative throughout
a nontrivial closed interval. Only almost every interior time must satisfy
the contact hypotheses for the same density family. No uniform bound or
time integrability of the spatial squared norm is required. -/
theorem on_Icc {u v : ℝ} (huv : u < v)
    (hc : ∀ᵐ t ∂volume.restrict (Ioo u v), ∃ C, ContactAt μ R Y t C)
    (hy : ∀ t ∈ Icc u v, DifferentiableAt ℝ Y t)
    (hd : ContinuousOn (deriv Y) (Icc u v)) :
    ∀ t ∈ Icc u v, Commute (Y t) (deriv Y t) := by
  have hY : ContinuousOn Y (Icc u v) := fun t ht =>
    (hy t ht).continuousAt.continuousWithinAt
  have he : (fun t => Y t * deriv Y t) =ᵐ[volume.restrict (Icc u v)]
      (fun t => deriv Y t * Y t) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo,hc,
      (countable μ R Y).ae_notMem (volume.restrict (Ioo u v))] with t ht hct hn
    exact of_not_not fun h => hn ⟨hy t (Ioo_subset_Icc_self ht),hct,h⟩
  intro t ht
  exact Measure.eqOn_of_ae_eq he (hY.mul hd) (hd.mul hY)
    (closure_interior_Icc huv.ne).symm.subset ht

#print axioms countable
#print axioms on_Icc
#print axioms interval
#print axioms slope_bound
#print axioms quantitative
#print axioms blowup
#print axioms frequent
#print axioms commutes
#print axioms bounded

end ContactAt
end ADM.Slice
