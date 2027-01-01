import ModularTime.AreaEarlyResponse

/-! Log-area derivative of the Nicholson integral for the
transported position power. The identification of that power with
the Hankel expression uses the classical Nicholson identity. -/
noncomputable section
namespace ModularTime.Gowdy.Early
open Real Set MeasureTheory Filter Topology Cov Shared
set_option maxHeartbeats 1600000

def atten (y : ℝ) := 1/width y
def ratio (u v : ℝ) := v/(2*exp u)
def power (u : ℝ) := (2/π)*∫ v in Ioi (0:ℝ), atten (ratio u v)*bessel v

theorem atten_bounds (y : ℝ) : weight y ≤ atten y ∧ atten y ≤ 1 := by
  have h : 1 ≤ width y := le_sqrt_of_sq_le (by linarith only [sq_nonneg y])
  constructor
  · exact one_div_le_one_div_of_le (width_pos y)
      (by simpa using pow_le_pow_right₀ h (show 1 ≤ 3 by decide))
  exact one_div_le_one_div_of_le zero_lt_one h |>.trans (by norm_num)

theorem atten_cont : Continuous atten := by
  have h : Continuous width := continuous_iff_continuousAt.mpr
    (fun x => (width_deriv x).continuousAt)
  exact continuous_const.div h (fun x => (width_pos x).ne')

theorem atten_deriv (v u : ℝ) :
    HasDerivAt (fun x => atten (ratio x v)) (atten (ratio u v)-weight (ratio u v)) u := by
  have h : HasDerivAt (fun x => ratio x v) (-ratio u v) u := by
    convert (hasDerivAt_const u v).div ((hasDerivAt_exp u).const_mul 2)
      (show 2*exp u ≠ 0 by positivity) using 1
    unfold ratio
    field_simp
    ring
  have hh := (width_deriv _).comp u h
  have hp := width_pos (ratio u v)
  convert (hasDerivAt_const u (1:ℝ)).div hh hp.ne' using 1
  simp only [Function.comp_apply,atten,weight]
  field_simp
  linarith only [width_sq (ratio u v)]

theorem mult_int {f : ℝ → ℝ} (hc : Continuous f) (h : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (u : ℝ) :
    IntegrableOn (fun v => f (ratio u v)*bessel v) (Ioi (0:ℝ)) := by
  have hm : Continuous (fun v => f (ratio u v)) :=
    hc.comp (show Continuous (fun v => ratio u v) by unfold ratio;fun_prop)
  exact bessel_int.bdd_mul hm.aestronglyMeasurable
    ⟨1,fun y => by rw [norm_eq_abs,abs_of_nonneg (h _).1];exact (h _).2⟩

theorem weight_scale (u : ℝ) :
    (∫ v in Ioi (0:ℝ), weight (ratio u v)*bessel v) =
      2*exp u*(∫ y in Ioi (0:ℝ), bessel (2*exp u*y)*weight y) := by
  have h := integral_comp_mul_left_Ioi (fun v => weight (ratio u v)*bessel v)
    0 (show 0 < 2*exp u by positivity)
  have he (y : ℝ) : ratio u (2*exp u*y) = y := by unfold ratio;field_simp
  simp only [he,mul_zero,smul_eq_mul, mul_comm (weight _)] at h
  rw [h,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
  simp_rw [mul_comm (weight _)]

theorem power_deriv (u : ℝ) :
    HasDerivAt power (power u - 2*exp u*response u) u := by
  let F := fun x v => atten (ratio x v)*bessel v
  let G := fun x v => weight (ratio x v)*bessel v
  let μ := volume.restrict (Ioi (0:ℝ))
  have hi (x : ℝ) : Integrable (F x) μ :=
    mult_int atten_cont (fun z => ⟨(weight_pos z).le.trans (atten_bounds z).1,
      (atten_bounds z).2⟩) x
  have hj (x : ℝ) : Integrable (G x) μ :=
    mult_int weight_cont (fun z => ⟨(weight_pos z).le,weight_le z⟩) x
  have hb (v x : ℝ) : ‖F x v - G x v‖ ≤ |bessel v| := by
    dsimp [F,G]
    rw [← sub_mul,abs_mul,abs_of_nonneg
      (sub_nonneg.mpr (atten_bounds _).1)]
    exact mul_le_of_le_one_left (abs_nonneg _) ((sub_le_self _ (weight_pos _).le).trans
      (atten_bounds _).2)
  have hd (v x : ℝ) : HasDerivAt (fun t => F t v) (F x v - G x v) x := by
    simpa only [F,G,sub_mul] using (atten_deriv v x).mul_const (bessel v)
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (x₀:=u)
    (F':=fun x v => F x v - G x v) zero_lt_one
    (Eventually.of_forall (fun x => (hi x).aestronglyMeasurable)) (hi u)
    ((hi u).sub (hj u)).aestronglyMeasurable
    (Eventually.of_forall fun v x _ => hb v x)
    bessel_int.abs (Eventually.of_forall fun v x _ => hd v x)).2
  rw [integral_sub (hi u) (hj u)] at h
  convert h.const_mul (2/π) using 1
  unfold power response cross G F
  rw [weight_scale]
  ring

/-- At a point where the transported position power has ordinary
frequency-product derivative twice the transported cross, the
measured negative raw cross is exactly the above response. -/
theorem raw_moment {p : ℝ → ℝ} {u r : ℝ}
    (hp : ∀ a, p (exp a) = power a) (hr : HasDerivAt p (2*r) (exp u)) :
    p (exp u)/(2*exp u)-r = response u := by
  have h : HasDerivAt power (2*r*exp u) u := by
    rw [show power = p ∘ exp from funext (fun t => (hp t).symm)]
    exact hr.comp u (hasDerivAt_exp _)
  have he := h.unique (power_deriv u)
  rw [hp]
  field_simp
  linarith only [he]

end ModularTime.Gowdy.Early
