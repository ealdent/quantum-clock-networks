import SliceContactBound
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # One bounded truncation against an arbitrary integrable local density -/
noncomputable section
namespace ADM.Slice
open Filter Set MeasureTheory
open scoped Topology

variable {A : Type*} [NormedRing A]
  {α β : Type*}

/-- Remove points of large norm without altering the other values. -/
def boundedPart (F : α → A) (n : ℕ) (x : α) : A :=
  if ‖F x‖ ≤ (n : ℝ) then F x else 0

theorem boundedPart_bound (F : α → A) (n : ℕ) (x : α) :
    ‖boundedPart F n x‖ ≤ (n : ℝ) := by
  unfold boundedPart
  split
  · assumption
  · rw [norm_zero]
    positivity

theorem boundedPart_le (F : α → A) (n : ℕ) (x : α) :
    ‖boundedPart F n x‖ ≤ ‖F x‖ := by
  unfold boundedPart
  split
  · exact le_rfl
  · rw [norm_zero]
    exact norm_nonneg _

theorem boundedPart_tendsto (F : α → A) (x : α) :
    Tendsto (fun n => boundedPart F n x) atTop (𝓝 (F x)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖F x‖)]
    with n hn
  exact (if_pos hn).symm

variable [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} {F : α → A} {G : β → A}
  {D : Set α} {B m : ℝ}

theorem boundedPart_integrable (hf : Integrable F μ) (n : ℕ) :
    Integrable (boundedPart F n) μ := by
  let S := {x | ‖F x‖ ≤ (n : ℝ)}
  have hS : NullMeasurableSet S μ :=
    hf.aestronglyMeasurable.norm.nullMeasurableSet_le aestronglyMeasurable_const
  have e : boundedPart F n = S.indicator F := by
    ext x
    by_cases hx : ‖F x‖ ≤ (n : ℝ)
    · exact (if_pos hx).trans (indicator_of_mem (show x ∈ S from hx) F).symm
    exact (if_neg hx).trans (indicator_of_notMem (show x ∉ S from hx) F).symm
  rw [e]
  exact (hf.indicator (measurableSet_toMeasurable μ S)).congr
    (indicator_ae_eq_of_ae_eq_set hS.toMeasurable_ae_eq)

/-- The same exceptional sets work after truncating the second argument.
They need not be a jointly measurable family. -/
theorem contact_part (hc : ContactSets ν μ G F m) (n : ℕ) :
    ContactSets ν μ G (boundedPart F n) m := by
  filter_upwards [hc] with y hy
  obtain ⟨S,hS,hm,h⟩ := hy
  refine ⟨S,hS,hm,?_⟩
  filter_upwards [h] with x hx
  intro hs
  unfold boundedPart
  split
  · exact hx hs
  · exact Commute.zero_right _

variable [NormedAlgebra ℝ A]

theorem boundedPart_integral (hf : Integrable F μ) :
    Tendsto (fun n => ∫ x, boundedPart F n x ∂μ) atTop (𝓝 (∫ x, F x ∂μ)) :=
  tendsto_integral_of_dominated_convergence (fun x => ‖F x‖)
    (fun n => (boundedPart_integrable hf n).aestronglyMeasurable) hf.norm
    (fun n => Eventually.of_forall (boundedPart_le F n))
    (Eventually.of_forall (boundedPart_tendsto F))

/-- Pass a commutation identity with a fixed element through removal
of the cutoff, after proving the identity at each fixed threshold. -/
theorem commute_of_boundedPart (hf : Integrable F μ) {a : A}
    (hc : ∀ n, Commute (∫ x, boundedPart F n x ∂μ) a) :
    Commute (∫ x, F x ∂μ) a := by
  have h := boundedPart_integral hf
  exact tendsto_nhds_unique
    ((h.mul_const a).congr' (Eventually.of_forall fun n => (hc n).eq))
    (h.const_mul a)

variable [CompleteSpace A] [IsFiniteMeasure μ]

theorem contact_one_bounded (a : A) (hf : Integrable F μ)
    (hB : 0 ≤ B) (hb : ∀ᵐ x ∂μ, ‖F x‖ ≤ B)
    (hd : MeasurableSet D) (hm : μ.real D ≤ m)
    (hn : ∀ᵐ x ∂μ, x ∉ D → Commute a (F x)) :
    ‖(∫ x, F x ∂μ) * a - a * (∫ x, F x ∂μ)‖ ≤ 2 * B * m * ‖a‖ := by
  let M := ContinuousLinearMap.mul ℝ A
  let L := M.flip a - M a
  change ‖L (∫ x, F x ∂μ)‖ ≤ _
  rw [← L.integral_comp_comm hf]
  have hb' : ∀ᵐ x ∂μ, ‖L (F x)‖ ≤ D.indicator (fun _ => 2 * B * ‖a‖) x := by
    filter_upwards [hn,hb] with x hx he
    change ‖F x * a - a * F x‖ ≤ _
    by_cases h : x ∈ D
    · rw [indicator_of_mem h]
      refine ((norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))).trans ?_
      calc
        _ = 2 * ‖F x‖ * ‖a‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left he (by norm_num)) (norm_nonneg _)
    rw [(hx h).eq,sub_self,norm_zero,indicator_of_notMem h]
  refine (norm_integral_le_of_norm_le ((integrable_const _).indicator hd) hb').trans ?_
  rw [integral_indicator hd,setIntegral_const,smul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ 2 * B * ‖a‖)).trans_eq (by ring)

/-- Bound the first mean against an L¹ second density. The spatial contact
budget is required only in the direction from G to F. -/
theorem ContactSets.bounded (hc : ContactSets ν μ G F m)
    (hf : Integrable F μ) (hg : Integrable G ν)
    (hB : 0 ≤ B) (hb : ∀ᵐ x ∂μ, ‖F x‖ ≤ B) :
    ‖(∫ x, F x ∂μ) * (∫ y, G y ∂ν) - (∫ y, G y ∂ν) * (∫ x, F x ∂μ)‖ ≤
      2 * B * m * (∫ y, ‖G y‖ ∂ν) := by
  let M := ContinuousLinearMap.mul ℝ A
  let f := ∫ x, F x ∂μ
  let L := M f - M.flip f
  change ‖L (∫ y, G y ∂ν)‖ ≤ _
  rw [← L.integral_comp_comm hg]
  refine (norm_integral_le_of_norm_le (hg.norm.const_mul (2 * B * m)) ?_).trans_eq ?_
  · filter_upwards [hc] with y hy
    obtain ⟨D,hd,hm,hn⟩ := hy
    exact contact_one_bounded _ hf hB hb hd hm hn
  · rw [integral_const_mul]

theorem ContactSets.truncate (hc : ContactSets ν μ G F m)
    (hf : Integrable F μ) (hg : Integrable G ν) (n : ℕ) :
    ‖(∫ x, boundedPart F n x ∂μ) * (∫ y, G y ∂ν) -
        (∫ y, G y ∂ν) * (∫ x, boundedPart F n x ∂μ)‖ ≤
      2 * (n : ℝ) * m * (∫ y, ‖G y‖ ∂ν) :=
  (contact_part hc n).bounded (boundedPart_integrable hf n) hg (Nat.cast_nonneg _)
    (Eventually.of_forall (boundedPart_bound F n))

#print axioms boundedPart_integrable
#print axioms boundedPart_bound
#print axioms boundedPart_le
#print axioms boundedPart_tendsto
#print axioms boundedPart_integral
#print axioms commute_of_boundedPart
#print axioms contact_part
#print axioms contact_one_bounded
#print axioms ContactSets.bounded
#print axioms ContactSets.truncate

end ADM.Slice
