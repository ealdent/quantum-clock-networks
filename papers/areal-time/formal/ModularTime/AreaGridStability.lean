import ModularTime.AreaGridCoefficient

/-! Quantitative rigidity. The loss is bounded below by a wrapped
moment discrepancy and by the full cost of extra revolutions. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Grid
open Real MeasureTheory Filter Set
open scoped Topology
set_option maxHeartbeats 1200000

def arcSquare (t : ℝ) := arccos (cos t) ^ 2

theorem arc_square_le (t : ℝ) : arcSquare t ≤ t^2 :=
  (pow_le_pow_left₀ (arccos_nonneg _) (arc_bound t) 2).trans_eq (sq_abs t)

variable {n : ℕ} {B : ℝ} {α : Type*} [MeasurableSpace α]
  {μ : Measure α} [IsProbabilityMeasure μ] {f : α → ℝ}

theorem arc_int (hf : Measurable f) : Integrable (fun x => arcSquare (f x)) μ := by
  have h : Measurable (fun x => arcSquare (f x)) :=
    (continuous_arccos.measurable.comp hf.cos).pow_const _
  apply Integrable.of_bound h.aestronglyMeasurable (π^2)
  filter_upwards with x
  rw [norm_eq_abs,arcSquare,abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (arccos_nonneg _) (arccos_le_pi _) _

theorem log_gain (hf : Measurable f) (hz : Cancels (n+1) μ f)
    (hB : B ∈ Ioo (0:ℝ) 1) :
    (∫ j, logKernel B (center (n+1) j.val) ∂uniform (n+1)) +
      first n B * (∫ x, miss (n+1) (f x) ∂μ) ≤ ∫ x, logKernel B (f x) ∂μ := by
  have hm : Measurable (Function.uncurry kernel) :=
    kernel_meas _ _ measurable_fst measurable_snd
  have hc (s) (hs : s ∈ Ioc (0:ℝ) B) (t) : |kernel s t| ≤ 8/(1-B)^2 := by
    have h := kernel_range ⟨hs.1.le,hs.2⟩ hB.2 t
    rw [abs_of_nonneg h.1]; exact h.2
  have hw : Continuous (weight n) := by unfold weight; fun_prop
  have hh := integrate_gain (m := n+1) hf hm hc hw
    (z := ∫ x, miss (n+1) (f x) ∂μ)
    (fun s hs => kernel_gain hf hz ⟨hs.1,hs.2.trans_lt hB.2⟩)
  simp_rw [potential_formula (show B ∈ Ico (0:ℝ) 1 from ⟨hB.1.le,hB.2⟩),
    weight_first n hB.1.le] at hh
  unfold logKernel
  rw [integral_div,integral_div,← le_sub_iff_add_le',← sub_div,le_div_iff₀ hB.1]
  linarith only [hh]

theorem arc_gain (hf : Measurable f) (hz : Cancels (n+1) μ f)
    (hB : B ∈ Ioo (0:ℝ) 1) :
    (∫ j, integralLog B (center (n+1) j.val) ∂uniform (n+1)) +
      second n B * (∫ x, miss (n+1) (f x) ∂μ) ≤ ∫ x, arcSquare (f x) ∂μ := by
  have hw : Continuous (first n) := by unfold first; fun_prop
  have hh := integrate_gain (m := n+1) hf log_meas (fun _ hr => log_range hr hB.2)
    hw (z := ∫ x, miss (n+1) (f x) ∂μ)
    (fun s hs => log_gain hf hz ⟨hs.1,hs.2.trans_lt hB.2⟩)
  rw [first_second n hB.1.le] at hh
  apply hh.trans
  apply integral_mono (integral_finite hf hB.2) (arc_int hf)
  intro x
  change integralLog B (f x) ≤ arcSquare (f x)
  rw [integral_arc]
  exact integral_turn_bound ⟨hB.1.le,hB.2⟩ ⟨arccos_nonneg _,arccos_le_pi _⟩

theorem stability (hf : Measurable f) (hz : Cancels (n+1) μ f) :
    variance (n+1) + second n 1 * (∫ x, miss (n+1) (f x) ∂μ) ≤
      ∫ x, arcSquare (f x) ∂μ := by
  have hc : Continuous (second n) := by unfold second; fun_prop
  apply le_of_tendsto ((grid_limit (n+1)).add
    ((hc.continuousWithinAt (x := (1:ℝ)) (s := Iio 1)).tendsto.mul tendsto_const_nhds))
  filter_upwards [positive_radius] with B hB
  exact arc_gain hf hz hB

end ModularTime.Gowdy.HistoryReader.Grid
