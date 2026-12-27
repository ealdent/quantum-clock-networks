import Frontiers.path_capacity.extensions.Budget
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! The integrated oscillator law differentiated from both sides.
The atom at the running endpoint enters only the outgoing derivative. -/
namespace PathFlow
open MeasureTheory Set Filter Topology
noncomputable section

def kernel (t u : ℝ) := Real.sin (max (t-u) 0)

def before (t u : ℝ) := if u < t then Real.cos (t-u) else 0

def after (t u : ℝ) := if u ≤ t then Real.cos (t-u) else 0

theorem sin_lip (x y : ℝ) : |Real.sin x - Real.sin y| ≤ |x-y| := by
  rw [Real.sin_sub_sin, abs_mul, abs_mul]
  calc
    _ ≤ (|(2 : ℝ)| * |(x-y)/2|) * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (abs_nonneg _))
        (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
    _ = _ := by rw [abs_div]; norm_num; ring

theorem slope_bound (t y u : ℝ) : |slope (fun z => kernel z u) t y| ≤ 1 := by
  rw [slope_def_field, abs_div]
  by_cases e : y = t
  · simp [e]
  apply (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr e))).mpr
  rw [one_mul]
  exact (sin_lip _ _).trans ((abs_max_sub_max_le_abs (y-u) (t-u) 0).trans
    (by rw [sub_sub_sub_cancel_right]))

theorem before_deriv (t u : ℝ) :
    HasDerivWithinAt (fun z => kernel z u) (before t u) (Iio t) t := by
  by_cases a : u < t
  · rw [before, if_pos a]
    have h := ((hasDerivAt_id' t).sub_const u).sin.hasDerivWithinAt (s := Iio t)
    rw [mul_one] at h
    apply h.congr_of_eventuallyEq
    · filter_upwards [Ioo_mem_nhdsLT a] with z hz
      simp [kernel, max_eq_left (sub_nonneg.mpr hz.1.le)]
    · simp [kernel, max_eq_left (sub_nonneg.mpr a.le)]
  · rw [before, if_neg a]
    apply (hasDerivWithinAt_const t (Iio t) (0:ℝ)).congr_of_eventuallyEq
    · filter_upwards [self_mem_nhdsWithin] with z hz
      simp [kernel,max_eq_right (sub_nonpos.mpr (le_trans (le_of_lt hz) (le_of_not_gt a)))]
    · simp [kernel,max_eq_right (sub_nonpos.mpr (le_of_not_gt a))]

theorem after_deriv (t u : ℝ) :
    HasDerivWithinAt (fun z => kernel z u) (after t u) (Ioi t) t := by
  by_cases a : u ≤ t
  · rw [after, if_pos a]
    have h := ((hasDerivAt_id' t).sub_const u).sin.hasDerivWithinAt (s := Ioi t)
    rw [mul_one] at h
    apply h.congr_of_eventuallyEq
    · filter_upwards [self_mem_nhdsWithin] with z hz
      simp [kernel,max_eq_left (sub_nonneg.mpr (le_trans a (le_of_lt hz)))]
    · simp [kernel,max_eq_left (sub_nonneg.mpr a)]
  · rw [after, if_neg a]
    apply (hasDerivWithinAt_const t (Ioi t) (0:ℝ)).congr_of_eventuallyEq
    · filter_upwards [Ioo_mem_nhdsGT (lt_of_not_ge a)] with z hz
      simp [kernel,max_eq_right (sub_nonpos.mpr hz.2.le)]
    · simp [kernel,max_eq_right (sub_nonpos.mpr (lt_of_not_ge a).le)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure ℝ} {h : ℝ → E}

theorem weighted {f : ℝ → ℝ} (int : Integrable h μ) (meas : Measurable f)
    (small : ∀ t, |f t| ≤ 1) : Integrable (fun u => f u • h u) μ := by
  apply int.norm.mono' (meas.aestronglyMeasurable.smul int.aestronglyMeasurable)
  refine Eventually.of_forall fun u => ?_
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (small u)

theorem int_kernel (int : Integrable h μ) (t : ℝ) :
    Integrable (fun u => kernel t u • h u) μ :=
  weighted int (by unfold kernel; fun_prop) (fun _ => Real.abs_sin_le_one _)

theorem int_before (int : Integrable h μ) (t : ℝ) :
    Integrable (fun u => before t u • h u) μ := by
  apply weighted (f := before t) int (Measurable.ite (measurableSet_Iio (a:=t))
    (show Measurable (fun u => Real.cos (t-u)) by fun_prop) measurable_const)
  intro u
  by_cases e : u < t
  · rw [before,if_pos e]; exact Real.abs_cos_le_one _
  · simp [before,e]

theorem int_after (int : Integrable h μ) (t : ℝ) :
    Integrable (fun u => after t u • h u) μ := by
  apply weighted (f := after t) int (Measurable.ite (measurableSet_Iic (a:=t))
    (show Measurable (fun u => Real.cos (t-u)) by fun_prop) measurable_const)
  intro u
  by_cases e : u ≤ t
  · rw [after,if_pos e]; exact Real.abs_cos_le_one _
  · simp [after,e]

/-- Differentiate the running integral even at atoms. The same bound
‖h‖ controls both families of difference quotients. -/
theorem differentiate (int : Integrable h μ) {t : ℝ} {S : Set ℝ} (outside : t ∉ S)
    (f : ℝ → ℝ) (deriv : ∀ u, HasDerivWithinAt (fun z => kernel z u) (f u) S t) :
    HasDerivWithinAt (fun z => ∫ u, kernel z u • h u ∂μ) (∫ u, f u • h u ∂μ) S t := by
  rw [hasDerivWithinAt_iff_tendsto_slope' outside]
  let D := fun (y u : ℝ) => slope (fun z => kernel z u) t y • h u
  have eq : slope (fun z => ∫ u, kernel z u • h u ∂μ) t =
      fun y => ∫ u, D y u ∂μ := by
    funext y
    have e (u : ℝ) : D y u = (y-t)⁻¹ • (kernel y u • h u - kernel t u • h u) := by
      dsimp only [D]
      rw [slope_def_module, smul_eq_mul, mul_smul, sub_smul]
    simp only [e]
    rw [integral_smul, integral_sub (int_kernel int y) (int_kernel int t)]
    rfl
  rw [eq]
  apply tendsto_integral_filter_of_dominated_convergence (fun u => ‖h u‖)
  · refine Eventually.of_forall fun y =>
      (weighted int (f := fun u => slope (fun z => kernel z u) t y)
        (by simp only [slope_def_field,kernel]; fun_prop) (slope_bound t y)).aestronglyMeasurable
  · refine Eventually.of_forall fun y => Eventually.of_forall fun u => ?_
    change ‖slope (fun z => kernel z u) t y • h u‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (slope_bound _ _ _)
  · exact int.norm
  · exact Eventually.of_forall fun u =>
      ((hasDerivWithinAt_iff_tendsto_slope' outside).mp (deriv u)).smul tendsto_const_nhds

end
end PathFlow
