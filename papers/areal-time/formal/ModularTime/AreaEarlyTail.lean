import ModularTime.AreaEarlyMass

/-! The two kernels have identical total mass on the positive axis.
A bounded continuous weight then suffices for both large-product limits. -/
noncomputable section
namespace ModularTime.Gowdy.Early
open Real Set Filter MeasureTheory Topology Cov
set_option maxHeartbeats 1500000

def firstMoment (z t : ℝ) := z*first z t

theorem moment_inner (t : ℝ) :
    IntegrableOn (fun z => firstMoment z t) (Ioi 0) ∧
    (∫ z in Ioi (0:ℝ), firstMoment z t) = 1/cosh t := by
  let F := fun z => -(z*cosh t + 1)*exp (-(z*cosh t))/cosh t
  have hp := cosh_pos t
  have hd (x : ℝ) : HasDerivAt F (firstMoment x t) x := by
    have h := (hasDerivAt_id' x).mul_const (cosh t)
    convert (((h.add_const 1).neg.mul h.neg.exp).div_const (cosh t)) using 1
    simp only [Pi.neg_apply,firstMoment,first,beam,neg_mul]
    field_simp
    ring
  have he : Tendsto F atTop (𝓝 0) := by
    have hh := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).add
      tendsto_exp_neg_atTop_nhds_zero).comp (tendsto_id.atTop_mul_const hp)
    have hh' := hh.neg.div_const (cosh t)
    simpa only [F,Function.comp_def,id_eq,pow_one,zero_add,neg_zero,zero_div,
      add_mul,one_mul,neg_mul] using hh'
  have hi := integrableOn_Ioi_deriv_of_nonneg' (a:=(0:ℝ))
    (fun x _ => hd x) (fun x hx => mul_nonneg (le_of_lt hx) (mul_pos hp (exp_pos _)).le) he
  refine ⟨hi,?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => hd x) hi he]
  simp [F,neg_div]

theorem kernel_mass : IntegrableOn kernel (Ioi 0) ∧ (∫ z in Ioi (0:ℝ), kernel z) = π/2 := by
  apply radial_mass (f:=firstMoment) (by unfold Function.uncurry firstMoment first beam;fun_prop)
    (fun z hz t => (mul_pos hz (mul_pos (cosh_pos t) (exp_pos _))).le) _
    (fun t => (moment_inner t).1) (fun t => (moment_inner t).2)
  intro z hz
  unfold firstMoment
  rw [integral_const_mul,(convert_ray hz).2]

theorem scaled_mass {f g : ℝ → ℝ} (hi : IntegrableOn f (Ioi 0))
    (hm : (∫ z in Ioi (0:ℝ), f z) = π/2) (hc : Continuous g)
    (hb : ∀ v, 0 ≤ g v ∧ g v ≤ 1) (hg : g 0 = 1) :
    Tendsto (fun x : ℝ => ∫ v in Ioi (0:ℝ), g (v/(2*x))*f v) atTop (𝓝 (π/2)) := by
  rw [← hm]
  apply tendsto_integral_filter_of_dominated_convergence (fun v => ‖f v‖) _ _ hi.norm
  · filter_upwards with v
    have he := (tendsto_id.const_mul_atTop (show (0:ℝ) < 2 by norm_num)).const_div_atTop v
    simpa only [Function.comp_def,id_eq,hg,one_mul] using ((hc.tendsto _).comp he).mul_const (f v)
  · filter_upwards with x
    exact (hc.comp (show Continuous (fun v : ℝ => v/(2*x))
      by fun_prop)).aestronglyMeasurable.mul hi.aestronglyMeasurable
  filter_upwards with x
  filter_upwards with v
  rw [norm_mul,norm_eq_abs,abs_of_nonneg (hb _).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (hb _).2

end ModularTime.Gowdy.Early
