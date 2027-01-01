import GowdyArealScalingBase
import GowdyVolumeFlowWindow

/-! # From translated half-line masses to all Weyl phase coefficients

The measure carried by any square-integrable vector is finite, including
at zero. Its closed half-line masses determine it without moment hypotheses. -/
noncomputable section
namespace ADM.Gowdy.VolumeWaveCDF
open History MeasureTheory Set VolumeFlow ArealWindow
open scoped InnerProductSpace
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {x y : Kin E} {r : ℝ}

theorem law_eq (h : ∀ t, ‖left (t+r) y‖^2 = ‖left t x‖^2) :
    law y = (law x).map (· + r) := by
  letI := ArealScaling.law_finite y
  apply Measure.ext_of_Iic
  intro t
  have he : (fun u : ℝ => u+r) ⁻¹' Iic t = Iic (t-r) := by
    ext u
    change u+r ≤ t ↔ u ≤ t-r
    rw [le_sub_iff_add_le]
  rw [Measure.map_apply (by fun_prop) measurableSet_Iic,he,
    law_apply measurableSet_Iic,law_apply measurableSet_Iic]
  have ht := h (t-r)
  rw [sub_add_cancel] at ht
  exact congrArg ENNReal.ofReal ht

theorem wave_char (z : Kin E) (p : ℝ) :
    ⟪z,ArealFree.W 0 p z⟫_ℂ = charFun (law z) p := by
  rw [ArealScaling.char_law,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ArealFree.W_ae 0 p z] with q hq
  rw [hq,zero_div,sub_zero,inner_smul_right,inner_self_eq_norm_sq_to_K]
  rfl

theorem wave_eq (h : ∀ t, ‖left (t+r) y‖^2 = ‖left t x‖^2) (p : ℝ) :
    ⟪y,ArealFree.W 0 p y⟫_ℂ = Weyl.phase (p*r) * ⟪x,ArealFree.W 0 p x⟫_ℂ := by
  rw [wave_char,wave_char,law_eq h,charFun_map_add_const,
    show ⟪r,p⟫_ℝ = p*r by simp [mul_comm],mul_comm]
  rfl

#print axioms law_eq
#print axioms wave_char
#print axioms wave_eq

end ADM.Gowdy.VolumeWaveCDF
