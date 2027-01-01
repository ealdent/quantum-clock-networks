import SliceFamily
import SliceSignalRate

/-! # A scale-independent Lipschitz constant for the terminal cutoff -/
noncomputable section
namespace ADM.Slice.Hardy
open Filter Set MeasureTheory Shift Pair
open scoped Topology ContDiff InnerProductSpace BoundedContinuousFunction
open Quantum.TorusAtlas (Atlas)
open Quantum.Motion (Launch)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1300000

variable {s c a T ε p t r : ℝ} {u : Atlas s c} {j : Fin 5}
  {γ : ℝ → Quantum.TorusAtlas.State}

theorem cut_scale (hT : 0 < T) (x : ℝ) : Family.cut T x = T * Family.cut 1 (x/T) := by
  have he : (T^2-x^2)/(T^2-(T/2)^2) = (1^2-(x/T)^2)/(1^2-(1/2)^2) := by
    have hd : 0 < T^2-(T/2)^2 := by nlinarith [sq_pos_of_pos hT]
    field_simp
  rw [Family.cut,Family.cut,he,← mul_assoc,mul_div_cancel₀ _ hT.ne']

private theorem cut_unit : ∃ C : ℝ, 0 < C ∧ ∀ r t : ℝ,
    |Family.cut 1 t - Family.cut 1 r| ≤ C * |t-r| := by
  have hc := Family.cut_smooth (show (0:ℝ) < 1 by norm_num)
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hc.continuous_deriv (by norm_num)).continuousOn
  have hmax : 0 < max 1 C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hb (x : ℝ) : ‖deriv (Family.cut 1) x‖ ≤ max 1 C := by
    by_cases hx : |x| ≤ 1
    · exact (hC x (abs_le.mp hx)).trans (le_max_right _ _)
    have hz : Family.cut 1 =ᶠ[𝓝 x] fun _ => (0:ℝ) := by
      filter_upwards [continuous_abs.continuousAt.eventually
        (lt_mem_nhds (lt_of_not_ge hx))] with y hy
      exact Family.cut_zero zero_lt_one hy.le
    rw [hz.deriv_eq,deriv_const',norm_zero]
    exact hmax.le
  refine ⟨max 1 C,hmax,fun r t => ?_⟩
  simpa only [Real.norm_eq_abs] using
    (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := Family.cut 1) (f' := deriv (Family.cut 1))
      (fun x _ => (hc.differentiable (by norm_num) x).hasDerivAt.hasDerivWithinAt)
      (fun x _ => hb x) (mem_univ r) (mem_univ t)

theorem cut_lipschitz : ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 0 < T → ∀ r t : ℝ,
    |Family.cut T t - Family.cut T r| ≤ C * |t-r| := by
  obtain ⟨C,hC,h⟩ := cut_unit
  refine ⟨C,hC,fun T hT r t => ?_⟩
  rw [cut_scale hT,cut_scale hT,← mul_sub,abs_mul,abs_of_pos hT]
  refine (mul_le_mul_of_nonneg_left (h (r/T) (t/T)) hT.le).trans_eq ?_
  rw [← sub_div,abs_div,abs_of_pos hT,mul_left_comm,mul_div_cancel₀ _ hT.ne']

#print axioms cut_scale
#print axioms cut_lipschitz

end ADM.Slice.Hardy
