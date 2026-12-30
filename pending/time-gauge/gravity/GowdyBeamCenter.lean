import GowdyBeamCoordinates

/-! # Localization on the common translation orbit, including the moving high mode -/
noncomputable section
namespace ADM.Gowdy.Beam
open MeasureTheory Weyl Physical Renorm Product Filter UV Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200


open Defect (low high)

/-- The two sites are probed on the same copy. -/
def joint (h : ℝ) (u v : Label) : Op Sector :=
  interferometer 0 (idx h+1) (scaleProbe h 0 u) (scaleProbe h (idx h+1) v)

def referenceSignal (A h : ℝ) (t : Time) (u v : Label) : ℂ :=
  mean fun θ => phase (character (low A) t u θ + character (high A (idx h)) t v θ)

/-- The high site is viewed in its energy scaling. There is one common
    translation parameter, including its high-frequency phase. -/
theorem centered {A : ℝ} (ha : 0 < A) (t : Time) (u v : Label) :
    Tendsto (fun h => signal (joint h u v) (ψ A h t) - referenceSignal A h t u v)
      small (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply tends ha (Eventually.of_forall fun _ => norm_nonneg _)
    ((stretch t*Real.sqrt (size u) + stretch t*Real.sqrt (size v))*circumference)
  filter_upwards [h_pos] with h hh
  have e := joint_signal (idx h) (extent A h) t 0 (idx h+1)
    (scaleProbe h 0 u) (scaleProbe h (idx h+1) v)
  simp only [(low_rep A h).phase hh,(high_rep A h).phase hh] at e
  apply e.trans
  rw [←mul_assoc,mul_add]
  exact mul_le_mul_of_nonneg_right
    (add_le_add (radius_large t hh _ u (low_freq.le.trans (wave_gt h).le))
      (radius_large t hh _ v (high_freq (idx h)).le)) circumference_pos.le

theorem low_centered {A : ℝ} (ha : 0 < A) (t : Time) (u : Label) :
    Tendsto (fun h => signal (Local 0 (scaleProbe h 0 u)) (ψ A h t))
      small (𝓝 (mean fun θ => phase (character (low A) t u θ))) := by
  rw [←tendsto_sub_nhds_zero_iff,tendsto_zero_iff_norm_tendsto_zero]
  apply tends ha (Eventually.of_forall fun _ => norm_nonneg _)
    (stretch t*Real.sqrt (size u)*circumference)
  filter_upwards [h_pos] with h hh
  have e := single_signal (idx h) (extent A h) t 0 (scaleProbe h 0 u)
  simp only [(low_rep A h).phase hh] at e
  apply e.trans
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (radius_large t hh _ u (low_freq.le.trans (wave_gt h).le)) circumference_pos.le

theorem centered_click {A : ℝ} (ha : 0 < A) (t : Time) (u v : Label) :
    Tendsto (fun h => click (joint h u v) (ψ A h t) -
      (1 - (referenceSignal A h t u v).re)/2) small (𝓝 0) := by
  have H := ((Complex.continuous_re.tendsto _).comp (centered ha t u v)).neg.div_const 2
  simp only [Complex.zero_re,neg_zero,zero_div] at H
  refine H.congr fun h => ?_
  simp only [Function.comp_apply,Complex.sub_re,click_formula,unit,one_pow]
  ring

#print axioms centered
#print axioms centered_click
#print axioms low_centered

end ADM.Gowdy.Beam
