import SliceShiftBase
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # A compactly supported unit state outside the generator domain -/
noncomputable section
namespace ADM.Slice.Shift
open MeasureTheory Filter Set
open scoped Topology
set_option maxHeartbeats 700000

/-- For a positive small shift the old support loses at least the subinterval
[0,t/2]. No endpoint convention for the indicator matters. -/
theorem pulse_lower {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    t/2 ≤ ‖U t (pulse 0 1) - pulse 0 1‖ ^ 2 := by
  have h : ‖pulse 0 (t/2)‖ ≤ ‖U t (pulse 0 1) - pulse 0 1‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [pulse_ae 0 (t/2), Lp.coeFn_sub (U t (pulse 0 1)) (pulse 0 1),
      U_ae t (pulse 0 1), pulse_ae 0 1,
      (measurePreserving_sub_right volume t).quasiMeasurePreserving.ae (pulse_ae 0 1)]
      with r hp hd hu ho htau
    rw [hp, hd, Pi.sub_apply, hu, ho, htau]
    by_cases hr : r ∈ Icc 0 (t/2)
    · have h1 : r ∈ Icc (0:ℝ) 1 := ⟨hr.1, by linarith [hr.2]⟩
      have h2 : r - t ∉ Icc (0:ℝ) 1 := fun h2 => by linarith [hr.2,h2.1]
      rw [indicator_of_mem hr, indicator_of_notMem h2, indicator_of_mem h1,
        zero_sub, norm_neg]
    · rw [indicator_of_notMem hr, norm_zero]
      exact norm_nonneg _
  rw [pulse_norm (half_pos ht).le, sub_zero] at h
  exact (Real.sqrt_le_iff.mp h).2

theorem pulse_not_differentiable :
    ¬ DifferentiableAt ℝ (fun t => U t (pulse 0 1)) 0 := by
  intro hd
  have hh := hd.hasDerivAt.tendsto_slope_zero_right
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h := ht.mul (hh.norm.pow 2)
  rw [zero_mul] at h
  have hx : (1:ℝ)/2 ≤ 0 := by
    apply ge_of_tendsto h
    filter_upwards [self_mem_nhdsWithin, ht.eventually (gt_mem_nhds zero_lt_one)]
      with t ht0 ht1
    change 0 < t at ht0
    change t < 1 at ht1
    simp only [zero_add, U_zero, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos ht0]
    calc
      (1:ℝ)/2 = t⁻¹ * (t/2) := by field_simp
      _ ≤ t⁻¹ * ‖U t (pulse 0 1) - pulse 0 1‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (pulse_lower ht0 ht1.le) (inv_pos.mpr ht0).le
      _ = _ := by field_simp
  norm_num at hx

theorem no_bounded_generator :
    ¬ ∃ G : H →L[ℂ] H, ∀ ψ : H, HasDerivAt (fun t => U t ψ) (G ψ) 0 := by
  rintro ⟨G,h⟩
  exact pulse_not_differentiable (h _).differentiableAt

#print axioms pulse_not_differentiable
#print axioms no_bounded_generator

end ADM.Slice.Shift
