import ModularTime.AreaClockRoofIntegral

/-! No integrability hypothesis on a proposed decomposition is needed
for a continuous transfer cost with a cubic or faster tail. -/
noncomputable section
namespace ModularTime.Gowdy.ClockRoof
open Real Set MeasureTheory Filter Topology
set_option maxHeartbeats 1450000
variable {ι : Type*} {S : Finset ι} {t q : ι → ℝ} {a x k l s r d M : ℝ}
  {D : ℝ → ℝ}

theorem price_le (hl : 0 < l) (hk : l ≤ k) (hd : 0 ≤ d)
    (ha : a ∈ Icc (0:ℝ) 1) (x : ℝ) :
    ‖price k l (k*l*d) a x‖ ≤ k*d*x^2 := by
  have hp := hl.trans_le hk
  have hm : l ≤ line k l a := by
    unfold line
    linarith only [mul_le_mul_of_nonneg_right hk ha.1]
  let m := line k l a
  let b := radius (k*l*d) m x
  have he : b^2 = m^2+k*l*d*x^2 := radius_sq (by positivity) _ _
  have hb : m ≤ b := le_of_sq_le_sq (by rw [he];exact le_add_of_nonneg_right (by positivity))
    (radius_pos (by positivity) (hl.trans_le hm) x).le
  change ‖2*(b-m)‖ ≤ _
  rw [norm_eq_abs,abs_of_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr hb))]
  apply le_of_mul_le_mul_left _ hl
  have ht : 2*l ≤ b+m := by change l ≤ m at hm;linarith
  linarith only [he,mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hb)]

theorem relaxed_int (hr : 0 < r) (hs : r < s) (hu : s ≤ 1) (hc : Continuous D)
    (hd : ∀ y, 0 ≤ D y) (hm : ∀ y > 0, (1+y)*D y ≤ M/(1+y^2))
    (ha : a ∈ Icc (0:ℝ) 1) (x : ℝ) : IntegrableOn (relaxed s r D a x) (Ioi 0) := by
  have hi := integrableOn_Ioi_deriv_of_nonneg' (a:=(0:ℝ))
    (fun y _ => hasDerivAt_arctan y) (fun _ _ => by positivity)
    (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop)
  have ht : Continuous (relaxed s r D a x) := by
    unfold relaxed price radius line scaled wt
    fun_prop
  apply (hi.const_mul (M*x^2)).mono' ht.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with y hy
  change 0 < y at hy
  have h1 : wt r y ≤ wt s y := div_le_div_of_nonneg_right
    (Real.sqrt_le_sqrt (by linarith)) zero_le_two
  have h2 : wt s y ≤ 1+y := by
    unfold wt
    rw [div_le_iff₀ zero_lt_two]
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    nlinarith
  refine (price_le (positive_weight hr y) h1 (hd y) ha x).trans ?_
  exact (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right h2 (hd y)).trans (hm y hy))
    (sq_nonneg x)).trans_eq (by ring)

theorem common_price {D : ℝ → ℝ} (m : Mix S t q a x)
    (hx : 0 < x) (hm : x^2 < a*(1-a)) (hr : 0 < r) (hs : r < s) (hu : s ≤ 1)
    (hc : Continuous D) (hd : ∀ y, 0 ≤ D y) (h0 : 0 < D 0)
    (hf : ∀ y > 0, (1+y)*D y ≤ M/(1+y^2)) :
    (∫ y in Ioi 0, relaxed s r D a x y) < ∫ y in Ioi 0, joint s r D S t q y := by
  refine integral_strict m hx hm hr hs hc hd h0 ?_ (relaxed_int hr hs hu hc hd hf m.prob _)
  exact integrable_finset_sum (μ:=volume.restrict (Ioi (0:ℝ)))
    (f:=fun i y => t i*relaxed s r D (q i) (off (q i)) y) S
    fun i hi => (relaxed_int hr hs hu hc hd hf (m.points i hi) (off (q i))).const_mul _

end ModularTime.Gowdy.ClockRoof
