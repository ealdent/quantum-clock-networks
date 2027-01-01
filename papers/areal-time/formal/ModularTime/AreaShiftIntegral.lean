import ModularTime.AreaShiftDensity

/-! The angular shift as an actual integral against normalized Lebesgue
measure. The same secant estimate controls both integrability and the modulus. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Shift
open Real Set
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

open MeasureTheory Read

def correction (y : ℝ) := 1 - 2 * ∫ t, density y t ∂circle

variable {x y : ℝ}

theorem angle_cont (y : ℝ) : Continuous (fun t : ℝ => symbol t y) := by
  have hc : Continuous (fun t : ℝ => raw t y) := by
    unfold raw
    apply isCompact_Icc.continuous_sInf (f := fun t => reduced t y)
    change Continuous (fun p : ℝ × ℝ => reduced p.1 y p.2)
    unfold reduced chord
    fun_prop
  unfold symbol
  split_ifs
  · fun_prop
  · unfold chord; fun_prop
  exact hc.div_const _

theorem density_meas (y : ℝ) : Measurable (density y) := by
  have hb : Measurable chord := (show Continuous chord by unfold chord; fun_prop).measurable
  exact (((angle_cont y).measurable.log).sub hb.log).div hb

theorem density_one (t : ℝ) : density 1 t = 0 := by simp [density,symbol_one]

theorem density_int (hy : y ∈ Icc (0:ℝ) 1) : Integrable (density y) circle := by
  apply Integrable.of_bound (density_meas y).aestronglyMeasurable (π^2/16 * |y-1|)
  filter_upwards [circle_support] with t ht
  simpa [Real.norm_eq_abs,density_one] using density_lip (abs_le.mpr ⟨ht.1.le,ht.2⟩)
    hy (right_mem_Icc.mpr zero_le_one)

theorem correction_one : correction 1 = 1 := by simp [correction,density_one]

theorem correction_lip (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    |correction x - correction y| ≤ π^2/8 * |x-y| := by
  have h : ∀ᵐ t ∂circle, ‖density x t - density y t‖ ≤ π^2/16 * |x-y| := by
    filter_upwards [circle_support] with t ht
    rw [Real.norm_eq_abs]
    exact density_lip (abs_le.mpr ⟨ht.1.le,ht.2⟩) hx hy
  have hi := norm_integral_le_of_norm_le_const h
  rw [integral_sub (density_int hx) (density_int hy),Real.norm_eq_abs,
    show circle.real univ=1 by simp [measureReal_def],mul_one] at hi
  unfold correction
  rw [sub_sub_sub_cancel_left,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_sub_comm (∫ t, density y t ∂circle)]
  linarith only [hi]

end ModularTime.Gowdy.HistoryReader.Shift
