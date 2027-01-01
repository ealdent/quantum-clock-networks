import ModularTime.AreaEarlyCovarianceTail

/-! Monotone decrease of the instantaneous excess along the transported
ground. It is enough that the scaled raw response increases. -/
noncomputable section
namespace ModularTime.Gowdy.Early
open Real Set Filter Topology MeasureTheory Cov Shared
set_option maxHeartbeats 1150000

theorem weighted_response (u : ℝ) :
    exp u*response u = (1/π)*∫ v in Ioi (0:ℝ), weight (ratio u v)*bessel v := by
  rw [weight_scale,response,cross]
  ring

theorem scaled_response_mono : Monotone (fun u => exp u*response u) := by
  intro a b hab
  dsimp only
  rw [weighted_response,weighted_response]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hi := mult_int weight_cont (fun z => ⟨(weight_pos z).le,weight_le z⟩)
  apply integral_mono_ae (hi a) (hi b)
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with v hv
  have hp : 0 < v := hv
  have he : ratio b v ≤ ratio a v := by
    unfold ratio
    apply div_le_div_of_nonneg_left hp.le (by positivity)
    gcongr
  have hw := width_mono (by unfold ratio;positivity) he
  exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (pow_pos (width_pos _) _)
    (pow_le_pow_left₀ (width_pos _).le hw 3)) (bessel_nonneg _)

theorem slope_le_response (u : ℝ) : rawSlope (exp u) ≤ response u := by
  have hh := scaled_response_mono.deriv_nonneg (x:=u)
  change 0 ≤ deriv (exp * response) u at hh
  rw [((hasDerivAt_exp u).mul (response_deriv u)).deriv,mul_neg,← sub_eq_add_neg,
    ← mul_sub] at hh
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh (exp_pos _))

theorem gap_decreases : AntitoneOn transported.excess (Ioi 0) := by
  let g := fun x => correction 1 x*((momPower x-q 1 x*posPower x)/1)
  have hd (x : ℝ) (hx : x ∈ Ioi 0) : HasDerivAt transported.excess (g x) x :=
    (transported.load_deriv hx).sub_const 2
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi 0)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt)
  intro x hx
  have hp : 0 < x := interior_subset hx
  have h := slope_le_response (log x)
  rw [exp_log hp] at h
  have hr := rate_pos 1 x
  unfold g
  rw [momPower,add_sub_cancel_left,div_one,correction]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hp.le)

theorem ground_gap_pos {x : ℝ} (hx : 0 < x) : 0 < transported.excess x := by
  obtain ⟨y,hy,h⟩ := ((eventually_gt_atTop x).and
    (ground_gap_high.eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 1/64)))).exists
  exact lt_of_lt_of_le (pos_of_mul_pos_right h (pow_nonneg (hx.trans hy).le _))
    (gap_decreases (mem_Ioi.mpr hx) (mem_Ioi.mpr (hx.trans hy)) hy.le)

end ModularTime.Gowdy.Early
