import ModularTime.AreaShiftSymbol

/-! Continuity of the value on the closed interval follows from different
bounds at the two singular endpoints. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Shift
open Real Set
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

open Filter
open scoped Topology
variable {t y : ℝ}

theorem symbol_zero (t : ℝ) : symbol t 0 = t^2 := by simp [symbol]
theorem symbol_one (t : ℝ) : symbol t 1 = chord t := by simp [symbol]

theorem cont_zero (ht : |t| ≤ π) : ContinuousWithinAt (symbol t) (Icc 0 1) 0 := by
  have hc : ContinuousAt (fun y : ℝ => t^2/scale y) 0 := by
    apply continuousAt_const.div
    · unfold scale; fun_prop
    simp [scale]
  have hl := (hc.continuousWithinAt (s:=Icc 0 1)).tendsto
  simp only [show scale 0=1 by simp [scale],div_one] at hl
  unfold ContinuousWithinAt
  rw [symbol_zero]
  apply hl.squeeze' tendsto_const_nhds
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds zero_lt_one)] with y hy hu
    rcases hy.1.eq_or_lt with e|h
    · simp [← e,scale,symbol_zero]
    obtain ⟨a,ha,_,he,_⟩ := minimum ht ⟨h,hu⟩
    rw [he]
    exact action_lo_arc ⟨h,hu⟩ ha t
  filter_upwards [self_mem_nhdsWithin] using fun _ hy => upper ht hy

theorem cont_one (ht : |t| ≤ π) : ContinuousWithinAt (symbol t) (Icc 0 1) 1 := by
  have hc : ContinuousAt (fun y : ℝ => chord t/y) 1 :=
    continuousAt_const.div continuousAt_id one_ne_zero
  have hu := (hc.continuousWithinAt (s:=Icc 0 1)).tendsto
  simp only [div_one] at hu
  unfold ContinuousWithinAt
  rw [symbol_one]
  apply tendsto_const_nhds.squeeze' hu
  · filter_upwards [self_mem_nhdsWithin] using fun _ hy => lower ht hy
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds zero_lt_one)] with y hy hl
  rcases hy.2.eq_or_lt with e|h
  · simp [e,symbol_one]
  simpa [action] using symbol_le ht (show y ∈ Ioo (0:ℝ) 1 from ⟨hl,h⟩) t

theorem symbol_cont (ht : |t| ≤ π) : ContinuousOn (symbol t) (Icc 0 1) := by
  intro y hy
  rcases hy.1.eq_or_lt with e|hl
  · rw [← e]; exact cont_zero ht
  rcases hy.2.eq_or_lt with e|hu
  · rw [e]; exact cont_one ht
  have hc : ContinuousAt (fun y : ℝ => raw t y/(y*(1-y))) y :=
    (raw_cont t).continuousAt.div (by fun_prop) (mul_pos hl (sub_pos.mpr hu)).ne'
  apply ContinuousAt.continuousWithinAt
  apply hc.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hl hu] using fun _ h => symbol_int h t

end ModularTime.Gowdy.HistoryReader.Shift
