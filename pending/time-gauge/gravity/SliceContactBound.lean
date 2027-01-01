import SliceMean
import Mathlib.MeasureTheory.Function.L2Space

/-! # A quantitative commutator bound for small exceptional sets -/
noncomputable section
namespace ADM.Slice
open Filter Set MeasureTheory
open scoped Topology ENNReal

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} [IsFiniteMeasure ν]
  {F : α → A} {G : β → A} {D : Set β} {m : ℝ}

/-- One-sided locality with a volume budget. The exceptional sets need
not be chosen measurably as a function of the first point. -/
def ContactSets (μ : Measure α) (ν : Measure β) (F : α → A) (G : β → A) (m : ℝ) : Prop :=
  ∀ᵐ x ∂μ, ∃ D : Set β, MeasurableSet D ∧ ν.real D ≤ m ∧
    ∀ᵐ y ∂ν, y ∉ D → Commute (F x) (G y)

omit [NormedAlgebra ℝ A] [CompleteSpace A] in
private theorem local_mass (hg : Integrable G ν) (h₂ : Integrable (fun y => ‖G y‖^2) ν)
    (hm : ν.real D ≤ m) :
    (∫ y in D, ‖G y‖ ∂ν) ≤ Real.sqrt m * Real.sqrt (∫ y, ‖G y‖^2 ∂ν) := by
  have hG : MemLp (fun y => ‖G y‖) (ENNReal.ofReal 2) (ν.restrict D) := by
    rw [ENNReal.ofReal_ofNat]
    exact ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mpr h₂).norm.restrict _
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg
    (μ := ν.restrict D) (p := 2) (q := 2)
    (Real.holderConjugate_iff.mpr (by norm_num))
    (f := fun _ => (1:ℝ)) (g := fun y => ‖G y‖)
    (Eventually.of_forall fun _ => zero_le_one)
    (Eventually.of_forall fun _ => norm_nonneg _)
    (memLp_const (1:ℝ)) hG
  simp only [one_mul,one_pow,Real.rpow_two,← Real.sqrt_eq_rpow,setIntegral_const,
    smul_eq_mul,mul_one] at h
  refine h.trans (mul_le_mul (Real.sqrt_le_sqrt hm) (Real.sqrt_le_sqrt ?_)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  exact setIntegral_le_integral h₂ (Eventually.of_forall fun _ => sq_nonneg _)

/-- A single possibly singular local observable versus the second mean. -/
theorem contact_one (a : A) (hg : Integrable G ν)
    (h₂ : Integrable (fun y => ‖G y‖^2) ν)
    (hd : MeasurableSet D) (hm : ν.real D ≤ m)
    (hn : ∀ᵐ y ∂ν, y ∉ D → Commute a (G y)) :
    ‖a * (∫ y, G y ∂ν) - (∫ y, G y ∂ν) * a‖ ≤
      2 * ‖a‖ * (Real.sqrt m * Real.sqrt (∫ y, ‖G y‖^2 ∂ν)) := by
  let M := ContinuousLinearMap.mul ℝ A
  let L := M a - M.flip a
  change ‖L (∫ y, G y ∂ν)‖ ≤ _
  rw [← L.integral_comp_comm hg]
  have hb : ∀ᵐ y ∂ν, ‖L (G y)‖ ≤ (2 * ‖a‖) * D.indicator (fun z => ‖G z‖) y := by
    filter_upwards [hn] with y hy
    change ‖a * G y - G y * a‖ ≤ _
    by_cases h : y ∈ D
    · rw [indicator_of_mem h]
      refine ((norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))).trans_eq ?_
      ring
    rw [(hy h).eq,sub_self,norm_zero,indicator_of_notMem h,mul_zero]
  refine (norm_integral_le_of_norm_le ((hg.norm.indicator hd).const_mul _) hb).trans ?_
  rw [integral_const_mul,integral_indicator hd]
  exact mul_le_mul_of_nonneg_left (local_mass hg h₂ hm) (by positivity)

/-- No Fubini exchange and no joint measurability in the two points.
Only the first density's L¹ norm is used. -/
theorem ContactSets.bound (hc : ContactSets μ ν F G m) (hf : Integrable F μ)
    (hg : Integrable G ν) (h₂ : Integrable (fun y => ‖G y‖^2) ν) :
    ‖(∫ x, F x ∂μ) * (∫ y, G y ∂ν) - (∫ y, G y ∂ν) * (∫ x, F x ∂μ)‖ ≤
      2 * (∫ x, ‖F x‖ ∂μ) * (Real.sqrt m * Real.sqrt (∫ y, ‖G y‖^2 ∂ν)) := by
  let M := ContinuousLinearMap.mul ℝ A
  let g := ∫ y, G y ∂ν
  let L := M.flip g - M g
  change ‖L (∫ x, F x ∂μ)‖ ≤ _
  rw [← L.integral_comp_comm hf]
  refine (norm_integral_le_of_norm_le ((hf.norm.const_mul 2).mul_const
    (Real.sqrt m * Real.sqrt (∫ y, ‖G y‖^2 ∂ν))) ?_).trans_eq ?_
  · filter_upwards [hc] with x hx
    obtain ⟨D,hd,hm,hn⟩ := hx
    exact contact_one _ hg h₂ hd hm hn
  · rw [integral_mul_const,integral_const_mul]

theorem ContactSets.bound_sq (hc : ContactSets μ ν F G m) (hm : 0 ≤ m)
    (hf : Integrable F μ) (hg : Integrable G ν)
    (h₂ : Integrable (fun y => ‖G y‖^2) ν) :
    ‖(∫ x, F x ∂μ) * (∫ y, G y ∂ν) - (∫ y, G y ∂ν) * (∫ x, F x ∂μ)‖^2 ≤
      (2 * (∫ x, ‖F x‖ ∂μ))^2 * (m * (∫ y, ‖G y‖^2 ∂ν)) := by
  have he := pow_le_pow_left₀ (norm_nonneg _) (hc.bound hf hg h₂) 2
  rw [mul_pow (2 * _),mul_pow (Real.sqrt _),Real.sq_sqrt hm,
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at he
  exact he

#print axioms contact_one
#print axioms ContactSets.bound
#print axioms ContactSets.bound_sq

end ADM.Slice
