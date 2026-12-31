import MovingGaugeWindow
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! # From the uniform comparison on continuous tests to Borel events -/
noncomputable section
namespace ADM.MovingGauge
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
open MeasureTheory

variable {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {μ ν : Measure E} {C : ℝ}

/-- A comparison with the square of the L² density as the price. -/
def Dual (μ ν : Measure E) (C : ℝ) : Prop :=
  ∀ (f : E → ℝ), Continuous f → ∀ B : ℝ, (∀ x, ‖f x‖ ≤ B) →
    ∀ t : ℝ, 2*t * (∫ x, f x ∂ν) ≤ C * (∫ x, f x^2 ∂μ) + t^2

omit [NormedAddCommGroup E] [BorelSpace E] in
theorem bounded_int [IsFiniteMeasure μ] {f : E → ℝ} {B : ℝ}
    (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ B) : Integrable f μ :=
  (integrable_const B).mono' hf.aestronglyMeasurable (Eventually.of_forall hb)

omit [NormedAddCommGroup E] [BorelSpace E] in
theorem bounded_sq [IsFiniteMeasure μ] {f : E → ℝ} {B : ℝ}
    (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ B) : Integrable (fun x => f x^2) μ :=
  bounded_int (hf.pow_const 2) (B:=B^2) fun x => by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb x) _

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

private theorem approximate {f : E → ℝ} {B ε : ℝ}
    (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ B) (he : 0 < ε) :
    ∃ g : E → ℝ, Continuous g ∧ (∀ x, ‖g x‖ ≤ B) ∧
      (∫ x, ‖f x - g x‖ ∂μ) ≤ ε := by
  obtain ⟨g,hg,ig⟩ := (bounded_int (μ:=μ) hf hb).exists_boundedContinuous_integral_sub_le he
  let h (x : E) := max (min (g x) B) (-B)
  have hh : Continuous h := (g.continuous.min continuous_const).max continuous_const
  have hB (x : E) : ‖h x‖ ≤ B := by
    have hpos := (norm_nonneg _).trans (hb x)
    rw [Real.norm_eq_abs,abs_le]
    exact ⟨le_max_right ..,max_le (min_le_right ..) (by linarith)⟩
  refine ⟨h,hh,hB,le_trans ?_ hg⟩
  refine integral_mono ((bounded_int hf hb).sub (bounded_int hh.measurable hB)).norm
    ((bounded_int hf hb).sub ig).norm fun x => ?_
  change ‖f x - h x‖ ≤ ‖f x - g x‖
  have hx := abs_le.mp (show |f x| ≤ B from hb x)
  rw [Real.norm_eq_abs,Real.norm_eq_abs]
  calc
    _ = |max (min (f x) B) (-B) - max (min (g x) B) (-B)| := by
      rw [min_eq_left hx.2,max_eq_left hx.1]
    _ ≤ _ := by
      apply (abs_max_sub_max_le_abs ..).trans
      rcases le_total (g x) B with h'|h'
      · rw [min_eq_left hx.2,min_eq_left h']
      · rw [min_eq_left hx.2,min_eq_right h',abs_of_nonpos (sub_nonpos.mpr hx.2),
          abs_of_nonpos (sub_nonpos.mpr (hx.2.trans h'))]
        linarith

omit [NormedAddCommGroup E] [BorelSpace E] [IsFiniteMeasure μ] in
private theorem integral_gap {f g : E → ℝ} {ε : ℝ}
    (hfi : Integrable f μ) (hgi : Integrable g μ)
    (h : (∫ x, ‖f x - g x‖ ∂μ) ≤ ε) :
    |(∫ x, f x ∂μ) - ∫ x, g x ∂μ| ≤ ε := by
  rw [← integral_sub hfi hgi,← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans h

theorem Dual.measurable (hl : Dual μ ν C) (hC : 0 ≤ C)
    {f : E → ℝ} {B : ℝ} (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ B) (t : ℝ) :
    2*t * (∫ x, f x ∂ν) ≤ C * (∫ x, f x^2 ∂μ) + t^2 := by
  let L := |2*t| + C*(2*B)
  have hB := (norm_nonneg _).trans (hb 0)
  have hL : 0 < L+1 := by unfold L; positivity
  apply le_of_forall_pos_le_add
  intro η hη
  let ε := η/(L+1)
  have he : 0 < ε := div_pos hη hL
  obtain ⟨g,hg,bg,eg⟩ := approximate (μ:=μ+ν) hf hb he
  have hi := ((bounded_int (μ:=μ+ν) hf hb).sub (bounded_int hg.measurable bg)).norm
  have h₁ : (∫ x, ‖f x - g x‖ ∂ν) ≤ ε :=
    (integral_mono_measure (Measure.le_add_left le_rfl)
      (Eventually.of_forall fun _ => norm_nonneg _) hi).trans eg
  have h₂ : (∫ x, ‖f x - g x‖ ∂μ) ≤ ε :=
    (integral_mono_measure (Measure.le_add_right le_rfl)
      (Eventually.of_forall fun _ => norm_nonneg _) hi).trans eg
  have hd := integral_gap (bounded_int hf hb) (bounded_int hg.measurable bg) h₁
  have hw : (∫ x, g x^2 ∂μ) ≤ (∫ x, f x^2 ∂μ) + 2*B*ε := by
    have hi' : Integrable (fun x => ‖f x-g x‖) μ := ((bounded_int (μ:=μ) hf hb).sub (bounded_int hg.measurable bg)).norm
    refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₂ (by positivity)))
    rw [← integral_const_mul,← integral_add (bounded_sq hf hb) (hi'.const_mul _)]
    refine integral_mono (bounded_sq hg.measurable bg) ((bounded_sq hf hb).add (hi'.const_mul _)) fun x => ?_
    have ht : |f x+g x| ≤ 2*B := (abs_add_le _ _).trans (by
      rw [← Real.norm_eq_abs,← Real.norm_eq_abs,two_mul]
      exact add_le_add (hb x) (bg x))
    have hh := mul_le_mul_of_nonneg_right ht (abs_nonneg (f x - g x))
    rw [← abs_mul] at hh
    change g x^2 ≤ f x^2+2*B*‖f x-g x‖
    rw [Real.norm_eq_abs]
    linarith [(abs_le.mp hh).1]
  have hz := mul_le_mul_of_nonneg_left hd (abs_nonneg (2*t))
  rw [← abs_mul] at hz
  have heq : (L+1)*ε = η := mul_div_cancel₀ _ hL.ne'
  dsimp only [L] at heq
  linarith only [heq,he,(abs_le.mp hz).2,hl g hg B bg t,mul_le_mul_of_nonneg_left hw hC]

theorem Dual.event (hl : Dual μ ν C) (hC : 0 ≤ C) {s : Set E} (hs : MeasurableSet s) :
    ν.real s ^ 2 ≤ C * μ.real s := by
  let f := s.indicator (1 : E → ℝ)
  have hf : Measurable f := measurable_one.indicator hs
  have hb (x : E) : ‖f x‖ ≤ 1 := by by_cases h : x ∈ s <;> simp [f,h]
  have hsq : (fun x => f x ^ 2) = f := by
    funext x
    by_cases h : x ∈ s <;> simp [f,h]
  have hd := hl.measurable hC hf hb (ν.real s)
  rw [hsq] at hd
  unfold f at hd
  rw [integral_indicator_one hs, integral_indicator_one hs] at hd
  linarith

theorem Dual.ac (hl : Dual μ ν C) (hC : 0 ≤ C) : ν ≪ μ := by
  refine Measure.AbsolutelyContinuous.mk ?_
  intro s hs hz
  have hb := hl.event hC hs
  rw [measureReal_def,measureReal_def,hz,ENNReal.toReal_zero,mul_zero] at hb
  have hz' : (ν s).toReal = 0 := by nlinarith
  exact ((ENNReal.toReal_eq_zero_iff _).mp hz').resolve_right (measure_ne_top _ _)

#print axioms Dual.measurable
#print axioms Dual.event
#print axioms Dual.ac
end ADM.MovingGauge
