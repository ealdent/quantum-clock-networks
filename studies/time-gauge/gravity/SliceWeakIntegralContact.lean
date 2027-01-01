import SliceWeakIntegralAction

/-! # Small contact sets for operator fields measurable only on vectors -/
noncomputable section
namespace ADM.Slice
open Filter Set MeasureTheory Pair
open scoped Topology Pointwise
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1200000
open scoped InnerProductSpace
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {F : α → Op E} {a : α → ℝ} {H : β → Op E} {b : β → ℝ}

namespace WeakDensity

/-- Cauchy–Schwarz on an arbitrary measurable patch. -/
theorem mass (h : WeakDensity μ F a) [IsFiniteMeasure μ] {s : Set α} {m : ℝ}
    (hm : μ.real s ≤ m) :
    (∫ x in s, a x ∂μ) ≤ Real.sqrt m * Real.sqrt (∫ x, a x ^ 2 ∂μ) := by
  have hp : MemLp a (ENNReal.ofReal 2) (μ.restrict s) := by
    rw [ENNReal.ofReal_ofNat]
    exact ((memLp_two_iff_integrable_sq h.integrable.aestronglyMeasurable).mpr h.square).restrict _
  have he := integral_mul_le_Lp_mul_Lq_of_nonneg
    (μ:=μ.restrict s) (p:=2) (q:=2) (Real.holderConjugate_iff.mpr (by norm_num))
    (f:=fun _ => (1:ℝ)) (g:=a) (Eventually.of_forall fun _ => zero_le_one)
    (ae_restrict_of_ae h.nonneg) (memLp_const (1:ℝ)) hp
  simp only [one_mul,one_pow,Real.rpow_two,← Real.sqrt_eq_rpow,setIntegral_const,
    smul_eq_mul,mul_one] at he
  refine he.trans (mul_le_mul (Real.sqrt_le_sqrt hm) (Real.sqrt_le_sqrt ?_)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  exact setIntegral_le_integral h.square (Eventually.of_forall fun _ => sq_nonneg _)

theorem full_mass (h : WeakDensity μ F a) [IsFiniteMeasure μ] :
    (∫ x, a x ∂μ) ≤ Real.sqrt (μ.real univ) * Real.sqrt (∫ x, a x ^ 2 ∂μ) := by
  simpa only [setIntegral_univ] using h.mass (le_refl (μ.real univ))

variable [CompleteSpace E]

/-- Test on one vector at a time. No measurability of the operator norm
of the commutator or of its support is needed. -/
theorem commutator_le (h : WeakDensity μ F a) (B : Op E)
    {c : α → ℝ} (hc : Integrable c μ)
    (hb : ∀ᵐ x ∂μ, ‖F x * B - B * F x‖ ≤ c x) :
    ‖h.mean * B - B * h.mean‖ ≤ ∫ x, c x ∂μ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (integral_nonneg_of_ae
    (hb.mono fun _ hx => (norm_nonneg _).trans hx)) fun v => ?_
  rw [h.commutator,← integral_mul_const]
  refine norm_integral_le_of_norm_le (hc.mul_const _) ?_
  filter_upwards [hb] with x hx
  exact ((F x * B - B * F x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right hx (norm_nonneg _))

/-- One fixed bounded operator commutes off a measurable patch. -/
theorem localized (h : WeakDensity μ F a) (B : Op E)
    {s : Set α} (hs : MeasurableSet s)
    (he : ∀ᵐ x ∂μ, x ∉ s → Commute B (F x)) :
    ‖B * h.mean - h.mean * B‖ ≤ (2 * ‖B‖) * (∫ x in s, a x ∂μ) := by
  rw [norm_sub_rev]
  have hb : ∀ᵐ x ∂μ, ‖F x * B - B * F x‖ ≤ 2 * ‖B‖ * s.indicator a x := by
    filter_upwards [h.bound,he] with x hx hc
    by_cases hxs : x ∈ s
    · rw [indicator_of_mem hxs]
      refine ((norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))).trans ?_
      calc
        _ = 2 * ‖B‖ * ‖F x‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hx (by positivity)
    simp only [(hc hxs).eq,sub_self,norm_zero,indicator_of_notMem hxs,mul_zero,le_refl]
  refine (h.commutator_le B ((h.integrable.indicator hs).const_mul _) hb).trans_eq ?_
  rw [integral_const_mul,integral_indicator hs]

/-- The inner contacts may vary nonmeasurably with the outer point. -/
theorem contact [IsFiniteMeasure ν] (h : WeakDensity μ F a) (k : WeakDensity ν H b)
    {m : ℝ} (hc : ContactSets μ ν F H m) :
    ‖h.mean * k.mean - k.mean * h.mean‖ ≤
      2 * (∫ x, a x ∂μ) * (Real.sqrt m * Real.sqrt (∫ y, b y^2 ∂ν)) := by
  let C := Real.sqrt m * Real.sqrt (∫ y, b y^2 ∂ν)
  have hC : 0 ≤ C := by unfold C; positivity
  have hb : ∀ᵐ x ∂μ, ‖F x * k.mean - k.mean * F x‖ ≤ 2 * a x * C := by
    filter_upwards [hc,h.bound] with x hx ha
    obtain ⟨D,hD,hm,hcom⟩ := hx
    refine (k.localized _ hD hcom).trans ?_
    calc
      _ ≤ 2 * ‖F x‖ * C := mul_le_mul_of_nonneg_left (k.mass hm) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (by norm_num)) hC
  refine (h.commutator_le k.mean ((h.integrable.const_mul 2).mul_const C) hb).trans_eq ?_
  rw [integral_mul_const,integral_const_mul]

theorem contact_sq [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : WeakDensity μ F a) (k : WeakDensity ν H b)
    {m : ℝ} (hm : 0 ≤ m) (hc : ContactSets μ ν F H m) :
    defect h.mean k.mean ≤ (∫ x, a x^2 ∂μ) * (4 * μ.real univ * m) * (∫ y, b y^2 ∂ν) := by
  unfold defect
  have he := (h.contact k hc).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h.full_mass (by norm_num)) (by positivity))
  refine (pow_le_pow_left₀ (norm_nonneg _) he 2).trans_eq ?_
  simp only [mul_pow,Real.sq_sqrt hm,Real.sq_sqrt measureReal_nonneg,
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  ring

#print axioms mass
#print axioms commutator_le
#print axioms localized
#print axioms contact
#print axioms contact_sq
end WeakDensity
end ADM.Slice
