import ModularTime.AreaEarlyBessel

/-! Absolute integrability of the modified Bessel weight over the
positive axis, including the logarithmic singularity at zero. -/
noncomputable section
namespace ModularTime.Gowdy.Early
open Real Set MeasureTheory Filter Topology
set_option maxHeartbeats 1400000

theorem sech_int : IntegrableOn (fun t => 1/cosh t) (Ioi (0:ℝ)) := by
  have hc : Continuous (fun t => 1/cosh t) :=
    continuous_const.div continuous_cosh (fun t => (cosh_pos t).ne')
  apply ((integrableOn_exp_neg_Ioi 0).const_mul (2:ℝ)).mono' hc.aestronglyMeasurable
  filter_upwards with t
  have hp := cosh_pos t
  rw [norm_eq_abs,abs_of_pos (by positivity),exp_neg,← div_eq_mul_inv,
    div_le_div_iff₀ hp (exp_pos t),cosh_eq]
  linarith only [exp_pos (-t)]

theorem sech_mass : (∫ t in Ioi (0:ℝ), 1/cosh t) = π/2 := by
  have ht : Tendsto sinh atTop atTop :=
    tendsto_atTop_mono' atTop ((eventually_ge_atTop 0).mono
      (fun _ hx => self_le_sinh_iff.mpr hx)) tendsto_id
  have hd (x : ℝ) : HasDerivAt (fun t => arctan (sinh t)) (1/cosh x) x := by
    convert (hasDerivAt_arctan _).comp x (hasDerivAt_sinh x) using 1
    have hp := cosh_pos x
    rw [add_comm,← cosh_sq]
    field_simp
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => hd x) sech_int
    (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds |>.comp ht)]
  simp

theorem radial_mass {g : ℝ → ℝ} {f : ℝ → ℝ → ℝ} (hc : Continuous (Function.uncurry f))
    (hn : ∀ z, 0 < z → ∀ t, 0 ≤ f z t)
    (hg : ∀ z, 0 < z → (∫ t in Ioi (0:ℝ), f z t) = g z)
    (hi : ∀ t, IntegrableOn (fun z => f z t) (Ioi 0))
    (he : ∀ t, (∫ z in Ioi (0:ℝ), f z t) = 1/cosh t) :
    IntegrableOn g (Ioi 0) ∧ (∫ z in Ioi (0:ℝ), g z) = π/2 := by
  let μ := volume.restrict (Ioi (0:ℝ))
  have hp : Integrable (Function.uncurry f) (μ.prod μ) := by
    apply (integrable_prod_iff' hc.aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall hi,sech_int.congr ?_⟩
    filter_upwards with t
    rw [← he t]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with z hz
    exact ((norm_eq_abs _).trans (abs_of_nonneg (hn z hz t))).symm
  have hs : (fun z => ∫ t, f z t ∂μ) =ᵐ[μ] g :=
    (ae_restrict_mem (μ:=volume) measurableSet_Ioi).mono (fun z hz => hg z hz)
  refine ⟨hp.integral_prod_left.congr hs,?_⟩
  rw [← integral_congr_ae hs,integral_integral_swap hp]
  unfold μ
  simp_rw [he]
  exact sech_mass

theorem bessel_mass : IntegrableOn bessel (Ioi 0) ∧ (∫ z in Ioi (0:ℝ), bessel z) = π/2 := by
  have he (z t : ℝ) : beam z t = exp (-cosh t*z) := by
    unfold beam
    rw [neg_mul,neg_mul,mul_comm]
  apply radial_mass (f:=beam) (by unfold Function.uncurry beam;fun_prop)
    (fun z _ t => (exp_pos _).le) (fun _ _ => rfl)
  · intro t
    simp_rw [he]
    exact integrableOn_exp_mul_Ioi (neg_neg_of_pos (cosh_pos t)) _
  intro t
  simp_rw [he]
  rw [integral_exp_mul_Ioi (neg_neg_of_pos (cosh_pos t)),mul_zero,exp_zero,neg_div_neg_eq]

theorem bessel_int : IntegrableOn bessel (Ioi 0) := bessel_mass.1

theorem scaled_int {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun y => bessel (a*y)*weight y) (Ioi (0:ℝ)) := by
  have hb := (integrableOn_Ioi_comp_mul_left_iff bessel 0 ha).mpr
    (by rw [mul_zero];exact bessel_int)
  have h := hb.bdd_mul weight_cont.aestronglyMeasurable
    ⟨1,fun y => by rw [norm_eq_abs,abs_of_pos (weight_pos y)];exact weight_le y⟩
  simpa only [mul_comm (weight _)] using h

end ModularTime.Gowdy.Early
