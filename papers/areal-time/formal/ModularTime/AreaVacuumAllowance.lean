import ModularTime.AreaVacuumCoherence

/-! Allocate the clock envelope's derivative allowance across a
prescribed limiting law. The law may have atoms. -/
noncomputable section
namespace ModularTime.Gowdy.VacuumReadout
open MeasureTheory Set Filter Real
set_option maxHeartbeats 1000000
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {J : α → ℝ} {m M B z : ℝ}

def fill (J : α → ℝ) (z : ℝ) (x : α) := max (z-J x) 0
def volumeAt (μ : Measure α) (J : α → ℝ) (z : ℝ) := ∫ x, fill J z x ∂μ
def weight (J : α → ℝ) (z : ℝ) (x : α) := 1/max z (J x)

theorem fill_int (hj : Measurable J) (hl : ∀ x, m ≤ J x) (z : ℝ) :
    Integrable (fill J z) μ := by
  have hs : Measurable (fill J z) := (measurable_const.sub hj).max measurable_const
  refine Integrable.of_bound hs.aestronglyMeasurable (max (z-m) 0) ?_
  filter_upwards with x
  rw [norm_eq_abs,fill,abs_of_nonneg (le_max_right _ _)]
  exact max_le_max (sub_le_sub_left (hl x) _) le_rfl

theorem weight_int (hj : Measurable J) (hz : 0 < z) :
    Integrable (weight J z) μ := by
  have hs : Measurable (weight J z) := measurable_const.div (measurable_const.max hj)
  refine Integrable.of_bound hs.aestronglyMeasurable (1/z) ?_
  filter_upwards with x
  have h := le_max_left z (J x)
  rw [norm_eq_abs,weight,abs_of_pos (one_div_pos.mpr (hz.trans_le h))]
  exact one_div_le_one_div_of_le hz h

theorem fill_bound (hj : Measurable J) (hl : ∀ x, m ≤ J x) (z t : ℝ) :
    |volumeAt μ J z-volumeAt μ J t| ≤ |z-t| := by
  have ha := fill_int (μ:=μ) hj hl z
  have hb := fill_int (μ:=μ) hj hl t
  rw [volumeAt,volumeAt,← integral_sub ha hb]
  refine abs_integral_le_integral_abs.trans ?_
  have hh : (fun x => |fill J z x-fill J t x|) ≤ (fun _ => |z-t|) := by
    intro x
    simpa [fill,sub_sub_sub_cancel_right] using
      abs_max_sub_max_le_abs (z-J x) (t-J x) 0
  simpa [Measure.real] using
    integral_mono (ha.sub hb).abs (integrable_const _) hh

theorem volume_continuous (hj : Measurable J) (hl : ∀ x, m ≤ J x) :
    Continuous (volumeAt μ J) := by
  refine Metric.continuous_iff.mpr fun z ε hε => ⟨ε,hε,?_⟩
  intro t ht
  rw [Real.dist_eq] at ht ⊢
  exact (fill_bound hj hl _ _).trans_lt ht

theorem allocation (hj : Measurable J) (hl : ∀ x, m ≤ J x)
    (hu : ∀ x, J x ≤ M) (hm : m ≤ M) (hb : 0 ≤ B) :
    ∃ z ∈ Icc m (M+4*B), volumeAt μ J z = 4*B := by
  have he : fill J m = fun _ => 0 := funext fun x =>
    max_eq_right (sub_nonpos.mpr (hl x))
  have hz : volumeAt μ J m = 0 := by simp [volumeAt,he]
  have hk : 4*B ≤ volumeAt μ J (M+4*B) := by
    have h : (fun _ => 4*B) ≤ fill J (M+4*B) := fun x =>
      le_max_of_le_left (by linarith only [hu x])
    simpa [Measure.real,volumeAt] using
      integral_mono (integrable_const _) (fill_int (μ:=μ) hj hl _) h
  exact intermediate_value_Icc (by linarith : m ≤ M+4*B)
    (volume_continuous (μ:=μ) hj hl).continuousOn
    (show 4*B ∈ Icc _ _ from ⟨by linarith,hk⟩)

end ModularTime.Gowdy.VacuumReadout
