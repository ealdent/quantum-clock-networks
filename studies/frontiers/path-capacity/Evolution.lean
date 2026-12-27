import Frontiers.path_capacity.extensions.Kernel

/-! Consequences of the integral representation. M is the force Hx.
The left and right velocities and the free arcs are all calculated. -/
namespace PathFlow
open MeasureTheory Set Filter Topology
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure ℝ} {h : ℝ → E}
variable {b : ℝ} {x₀ : E}

def trajectory (μ : Measure ℝ) (h : ℝ → E) (x₀ : E) (b t : ℝ) :=
  Real.cos t • x₀ - b⁻¹ • ∫ u, kernel t u • h u ∂μ

def incoming (μ : Measure ℝ) (h : ℝ → E) (x₀ : E) (b t : ℝ) :=
  (-Real.sin t) • x₀ - b⁻¹ • ∫ u, before t u • h u ∂μ

def outgoing (μ : Measure ℝ) (h : ℝ → E) (x₀ : E) (b t : ℝ) :=
  (-Real.sin t) • x₀ - b⁻¹ • ∫ u, after t u • h u ∂μ

theorem left_deriv (int : Integrable h μ) (t : ℝ) :
    HasDerivWithinAt (trajectory μ h x₀ b) (incoming μ h x₀ b t) (Iio t) t :=
  ((Real.hasDerivAt_cos t).hasDerivWithinAt.smul_const x₀).sub
    ((differentiate int notMem_Iio_self (before t) (before_deriv t)).const_smul b⁻¹)

theorem right_deriv (int : Integrable h μ) (t : ℝ) :
    HasDerivWithinAt (trajectory μ h x₀ b) (outgoing μ h x₀ b t) (Ioi t) t :=
  ((Real.hasDerivAt_cos t).hasDerivWithinAt.smul_const x₀).sub
    ((differentiate int notMem_Ioi_self (after t) (after_deriv t)).const_smul b⁻¹)

theorem at_zero (s : ∀ᵐ u ∂μ, 0 ≤ u) :
    incoming μ h x₀ b 0 = 0 := by
  have e : (∫ u, before 0 u • h u ∂μ) = ∫ _ : ℝ, (0 : E) ∂μ := by
    apply integral_congr_ae
    filter_upwards [s] with u hu
    simp [before,not_lt.mpr hu]
  rw [incoming,e]
  simp

theorem jump [CompleteSpace E] (int : Integrable h μ) (pos : 0 < b) (t : ℝ) :
    μ.real {t} • h t = b • (incoming μ h x₀ b t - outgoing μ h x₀ b t) := by
  have diff : (∫ u, after t u • h u ∂μ) - (∫ u, before t u • h u ∂μ) = μ.real {t} • h t := by
    rw [← integral_sub (int_after int t) (int_before int t), ← integral_singleton h t,
      ← integral_indicator (measurableSet_singleton t)]
    apply integral_congr_ae
    refine Eventually.of_forall fun u => ?_
    rcases lt_trichotomy u t with a|rfl|a
    · simp [after,before,a.le,a,Set.indicator,a.ne]
    · simp [after,before]
    · simp [after,before,a.not_ge,a.not_gt,Set.indicator,a.ne']
  rw [incoming,outgoing,sub_sub_sub_cancel_left, ← smul_sub, diff,smul_inv_smul₀ pos.ne']

theorem combine (f g k : ℝ → ℝ) (a c : ℝ) (fi : Integrable (fun u => f u • h u) μ)
    (gi : Integrable (fun u => g u • h u) μ) (eq : ∀ u ∈ μ.support, k u = a*f u + c*g u) :
    (∫ u, k u • h u ∂μ) =
      a • (∫ u, f u • h u ∂μ) + c • (∫ u, g u • h u ∂μ) := by
  rw [← integral_smul, ← integral_smul, ← integral_add
    (show Integrable (fun u => a • f u • h u) μ from fi.smul a)
    (show Integrable (fun u => c • g u • h u) μ from gi.smul c)]
  apply integral_congr_ae
  filter_upwards [Measure.support_mem_ae] with u hu
  rw [eq u hu, add_smul, mul_smul, mul_smul]

theorem formula {t z u : ℝ} (lt : t < z) (skip : u ≤ t ∨ z ≤ u) :
    kernel z u = Real.cos (z-t) * kernel t u + Real.sin (z-t) * after t u ∧
    before z u = -Real.sin (z-t) * kernel t u + Real.cos (z-t) * after t u := by
  rcases skip with a|a
  · have uz := a.trans_lt lt
    rw [kernel,kernel,before,after,if_pos a,if_pos uz, max_eq_left (sub_nonneg.mpr a),
      max_eq_left (sub_nonneg.mpr uz.le), show z-u = (z-t)+(t-u) by ring, Real.sin_add,
      Real.cos_add]
    constructor <;> ring
  · have tu := lt.trans_le a
    simp [kernel, max_eq_right (sub_nonpos.mpr a), max_eq_right (sub_nonpos.mpr tu.le),
      before,after,tu.not_ge,not_lt.mpr a]

theorem free (int : Integrable h μ) {t z : ℝ} (lt : t < z)
    (skip : ∀ u ∈ μ.support, t < u → z ≤ u) :
    trajectory μ h x₀ b z =
      Real.cos (z-t) • trajectory μ h x₀ b t + Real.sin (z-t) • outgoing μ h x₀ b t ∧
    incoming μ h x₀ b z =
      (-Real.sin (z-t)) • trajectory μ h x₀ b t + Real.cos (z-t) • outgoing μ h x₀ b t := by
  have gap (u : ℝ) (hu : u ∈ μ.support) : u ≤ t ∨ z ≤ u := (le_or_gt u t).imp_right (skip u hu)
  have a := combine _ _ (kernel z) _ _ (int_kernel int t) (int_after int t)
    (fun u hu => (formula lt (gap u hu)).1)
  have k := combine _ _ (before z) _ _ (int_kernel int t) (int_after int t)
    (fun u hu => (formula lt (gap u hu)).2)
  have cs : Real.cos z = Real.cos (z-t)*Real.cos t - Real.sin (z-t)*Real.sin t :=
    by rw [← Real.cos_add, sub_add_cancel]
  have sn : Real.sin z = Real.sin (z-t)*Real.cos t + Real.cos (z-t)*Real.sin t :=
    by rw [← Real.sin_add, sub_add_cancel]
  simp only [trajectory,incoming,outgoing,a,k,cs,sn]
  constructor <;> module

end
end PathFlow
