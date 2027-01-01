import ConeInjectDifference
import ConeInjectTerminal
import ConeInjectLimit

/-! # Faithfulness of the completed finite-time position observation

A smooth compact solution with zero terminal position has zero charge.
Passing this fact to the completion requires two estimates. The smoothed
charge is uniformly continuous on bounded sets of initial data, and at
each *fixed* scale the charge is bounded by the terminal position norm
times the initial data norm. The latter bound need not be uniform.
-/
noncomputable section
namespace ADM.Cone.KG.Observe
open MeasureTheory Set Filter
open scoped Interval Topology ContDiff InnerProductSpace
set_option maxHeartbeats 900000
variable {κ v h : ℝ} {U : ℝ × ℝ → ℝ} {f g : Field}
namespace Smooth

private theorem kernel_control (hv : v ≠ 0) (hu : Regular U) (hc : Controlled U)
    (κ s : ℝ) (w : H) (hw : T hv hu κ s w = 0) :
    ∃ C : ℝ, ∀ f : State v U κ, ∀ h ∈ Ioc (0:ℝ) 1,
      ‖Q h f.1 f.1 s‖ ≤ C * ‖position 0 f - w‖ * (‖position 0 f‖ + ‖w‖) := by
  obtain ⟨C,_,hC⟩ := Q_difference hv hu hc κ s
  refine ⟨C,fun f h hh => ?_⟩
  obtain ⟨D,_,hD⟩ := Q_terminal hv hu hc κ s hh
  have e (y : H) : ‖Q h f.1 f.1 s‖ ≤
      C * ‖position 0 f - y‖ * (‖position 0 f‖ + ‖y‖) + D * (‖T hv hu κ s y‖ * ‖y‖) := by
    refine (position_dense hv hu.smooth κ).induction_on y ?_ ?_
    · exact isClosed_le continuous_const
        (((continuous_const.mul (continuous_const.sub continuous_id).norm).mul
          (continuous_const.add continuous_norm)).add
          (continuous_const.mul ((T hv hu κ s).continuous.norm.mul continuous_norm)))
    · intro g
      rw [T_position]
      exact (norm_le_norm_sub_add _ _).trans (add_le_add (hC h hh f g) (hD g))
  simpa only [hw, norm_zero, zero_mul, mul_zero, add_zero] using e w

theorem kernel_zero (hv : v ≠ 0) (hu : Regular U) (hc : Controlled U) (hk : κ ≠ 0)
    (s : ℝ) {w : H} (hw : T hv hu κ s w = 0) : w = 0 := by
  obtain ⟨C,hC⟩ := kernel_control hv hu hc κ s w hw
  have e (y : H) : ‖2 * Complex.I * (κ:ℂ) * (‖y‖^2:ℂ)‖ ≤
      C * ‖y - w‖ * (‖y‖ + ‖w‖) := by
    refine (position_dense hv hu.smooth κ).induction_on y ?_ ?_
    · exact isClosed_le
        (continuous_const.mul ((Complex.continuous_ofReal.comp continuous_norm).pow 2)).norm
        ((continuous_const.mul (continuous_id.sub continuous_const).norm).mul
          (continuous_norm.add continuous_const))
    · intro f
      exact le_of_tendsto (Q_data_limit s f).norm
        (Eventually.mono (Ioc_mem_nhdsGT zero_lt_one) (fun h hh => hC f h hh))
  have hz := e w
  rw [sub_self, norm_zero, mul_zero, zero_mul, norm_le_zero_iff] at hz
  have hn : 2 * Complex.I * (κ:ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hk)
  have hzero := (mul_eq_zero.mp hz).resolve_left hn
  exact norm_eq_zero.mp (Complex.ofReal_eq_zero.mp (pow_eq_zero hzero))

end Smooth

/-- This condition controls the change of the potential under displacements
of size h on the spatial interval of radius 1/h. -/
theorem T_injective_controlled (hv : v ≠ 0) (hu : Regular U) (hc : Smooth.Controlled U)
    (hk : κ ≠ 0) (s : ℝ) : Function.Injective (T hv hu κ s) := by
  intro f g hfg
  apply sub_eq_zero.mp
  exact Smooth.kernel_zero hv hu hc hk s (by rw [map_sub,hfg,sub_self])

/-- No regularity of coefficients in their own right is assumed. It is
enough for the real potential to satisfy the observation hypotheses. -/
theorem T_injective_quadratic (hv : v ≠ 0) (hu : Regular U)
    (hq : ∀ t : ℝ, ∃ a b : ℝ, ∀ x : ℝ, U (t,x) = a + b*x^2)
    (hk : κ ≠ 0) (s : ℝ) : Function.Injective (T hv hu κ s) :=
  T_injective_controlled hv hu (Smooth.quadratic_controlled hu.smooth.continuous hq) hk s

#print axioms Smooth.kernel_zero
#print axioms T_injective_controlled
#print axioms T_injective_quadratic
end ADM.Cone.KG.Observe
