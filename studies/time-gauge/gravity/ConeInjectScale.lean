import ConeInjectSize
import ConeInjectSmooth

/-! # A shrinking average and growing observation window

A spatial displacement of size h changes a quadratic potential by at
most a time-local constant throughout the window of radius 1/h.
-/
noncomputable section
namespace ADM.Cone.KG.Observe.Smooth
open MeasureTheory Set Filter
open scoped Interval Topology ContDiff InnerProductSpace
set_option maxHeartbeats 900000
variable {κ v h : ℝ} {U : ℝ × ℝ → ℝ} {f g : Field}

/-- This modulus suffices for injectivity. It allows more than quadratic potentials. -/
def Controlled (U : ℝ × ℝ → ℝ) : Prop :=
  ∀ s : ℝ, ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ uIcc 0 s, ∀ h ∈ Ioc (0:ℝ) 1,
    ∀ x ∈ Icc (-h⁻¹) h⁻¹, ∀ r ∈ Icc (0:ℝ) 1, |U (t,x)-U (t,x+h*r)| ≤ B

theorem window_size (hh : 0 < h) {x : ℝ} (hx : x ∈ Icc (-h⁻¹) h⁻¹) : |h*x| ≤ 1 := by
  rw [abs_mul, abs_of_pos hh]
  exact (mul_le_mul_of_nonneg_left (abs_le.mpr hx) hh.le).trans (mul_inv_cancel₀ hh.ne').le

theorem quadratic_controlled (hu : Continuous U)
    (hq : ∀ t : ℝ, ∃ a b : ℝ, ∀ x : ℝ, U (t,x) = a + b*x^2) : Controlled U := by
  intro s
  have hc : Continuous (fun t => U (t,1)-U (t,0)) :=
    (hu.comp (continuous_id.prodMk continuous_const)).sub
      (hu.comp (continuous_id.prodMk continuous_const))
  obtain ⟨M,hM⟩ := (isCompact_uIcc (a := (0:ℝ)) (b := s)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨|M| * 3, by positivity, fun t ht h hh x hx r hr => ?_⟩
  obtain ⟨a,b,hab⟩ := hq t
  have hb : |b| ≤ |M| := by
    have e := (hM t ht).trans (le_abs_self _)
    simpa only [hab, one_pow, zero_pow (by decide : (2:ℕ) ≠ 0), mul_one, mul_zero,
      add_zero, add_sub_cancel_left, Real.norm_eq_abs] using e
  have hx' := window_size hh.1 hx
  have hhr : |h*r| ≤ 1 := by
    rw [abs_mul, abs_of_pos hh.1, abs_of_nonneg hr.1]
    exact mul_le_one₀ hh.2 hr.1 hr.2
  have hsq : |2*(h*x)*r+(h*r)^2| ≤ 3 := by
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2),
      abs_of_nonneg hr.1, abs_pow]
    have e := mul_le_one₀ hx' hr.1 hr.2
    nlinarith only [e,pow_le_one₀ (abs_nonneg _) hhr (n := 2)]
  rw [hab, hab, show a + b*x^2 - (a + b*(x+h*r)^2) =
    -(b*(2*(h*x)*r+(h*r)^2)) by ring, abs_neg, abs_mul]
  exact mul_le_mul hb hsq (abs_nonneg _) (abs_nonneg _)

def cut (h x : ℝ) : ℝ := 1-(h*x)^2
def cut' (h x : ℝ) : ℝ := -2*h*(h*x)

theorem cut_cont (h : ℝ) : Continuous (cut h) := by unfold cut; fun_prop

theorem cut_deriv (h x : ℝ) : HasDerivAt (cut h) (cut' h x) x := by
  convert (((hasDerivAt_id' x).const_mul h).pow 2).const_sub 1 using 1
  unfold cut'
  ring

theorem cut_ends (hh : 0 < h) : cut h (-h⁻¹) = 0 ∧ cut h h⁻¹ = 0 := by
  simp [cut, mul_inv_cancel₀ hh.ne']

theorem cut_le (hh : 0 < h) {x : ℝ} (hx : x ∈ Icc (-h⁻¹) h⁻¹) : |cut h x| ≤ 1 := by
  rw [cut, abs_le]
  have e := pow_le_one₀ (abs_nonneg _) (window_size hh hx) (n := 2)
  rw [sq_abs] at e
  constructor <;> linarith [sq_nonneg (h*x)]

theorem cut'_le (hh : 0 < h) {x : ℝ} (hx : x ∈ Icc (-h⁻¹) h⁻¹) : |cut' h x| ≤ 2*h := by
  rw [cut', abs_mul, abs_mul, abs_neg, abs_of_pos hh, abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact mul_le_of_le_one_right (by positivity) (window_size hh hx)

theorem avg_size {w : ℝ → ℝ} (hw : ∀ r ∈ Icc (0:ℝ) 1, |w r| ≤ 500) (hf : Continuous f)
    (h : ℝ) (p : ℝ × ℝ) : ‖avg w h f p‖ ≤ 500 * size h f p := by
  have hc : Continuous (fun r : ℝ => ‖f (p.1,p.2+h*r)‖) :=
    (hf.comp (continuous_const.prodMk
      (continuous_const.add (continuous_const.mul continuous_id)))).norm
  unfold avg size
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one _
    ((continuous_const.mul hc).intervalIntegrable _ _)
  refine ae_of_all _ fun r hr => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hw r (Ioc_subset_Icc_self hr)) (norm_nonneg _)

theorem S_size (hf : Continuous f) (h : ℝ) (p : ℝ × ℝ) : ‖S h f p‖ ≤ 500 * size h f p :=
  avg_size W_bound hf h p

theorem S_dx_size (hf : ContDiff ℝ 2 f) (hh : 0 < h) (p : ℝ × ℝ) :
    h * ‖S h (dx f) p‖ ≤ 500 * size h f p := by
  have e := congrArg norm (S_gradient hf h p)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh, norm_neg] at e
  exact e.le.trans (avg_size W₁_bound hf.continuous h p)

theorem S_dxx_size (hf : ContDiff ℝ 2 f) (hh : 0 < h) (p : ℝ × ℝ) :
    ‖S h (dx (dx f)) p‖ ≤ (500 / h^2) * size h f p := by
  have e := congrArg norm (S_laplacian hf h p)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh] at e
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀' (sq_pos_of_pos hh)).mpr (e.le.trans (avg_size W₂_bound hf.continuous h p))

#print axioms quadratic_controlled
#print axioms cut'_le
#print axioms S_size
#print axioms S_dx_size
#print axioms S_dxx_size
end ADM.Cone.KG.Observe.Smooth
