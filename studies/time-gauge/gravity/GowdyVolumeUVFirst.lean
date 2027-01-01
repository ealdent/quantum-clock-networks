import GowdyVolumeUVFirstScale

/-! # Uniform scaled-frequency limit and profile formula

The family of solutions is arbitrary. In particular, the proof uses
no parameter regularity of the chosen solutions. -/
noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter Set MeasureTheory
open Weyl (phase)
open Complex (I)
open scoped Topology Interval InnerProductSpace ComplexConjugate
set_option maxHeartbeats 920000
set_option maxRecDepth 3200
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200

theorem profile_uniform (S : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b : ℝ in 𝓝[≠] 0, ∀ (w : ℝ) (p : Pair w 0), |w*b| ≤ S →
      ‖p.v b / (b:ℂ) - profile (w*b)‖ < ε := by
  have hz : Tendsto (fun b : ℝ => |b|) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [abs_zero] using
      (continuous_abs.continuousAt (x := (0:ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
  have he := hz.const_mul (Real.exp 2 * (1+S))
  rw [mul_zero] at he
  filter_upwards [self_mem_nhdsWithin,hz.eventually (gt_mem_nhds zero_lt_one),
    he.eventually (gt_mem_nhds hε)] with b hb hb' hsmall
  intro w p hw
  refine lt_of_le_of_lt ((p.profile_scaled_bound hb'.le hb).trans ?_) hsmall
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add le_rfl hw)
    (Real.exp_pos _).le) (abs_nonneg _)

theorem profile_uniform_on (p : ∀ b s : ℝ, Pair (s/b) 0)
    {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun b s => (p b s).v b / (b:ℂ)) profile (𝓝[≠] 0) K := by
  obtain ⟨S,hS⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [self_mem_nhdsWithin,profile_uniform S hε] with b hb h
  intro s hs
  have he : s/b*b = s := div_mul_cancel₀ _ (show b ≠ 0 from hb)
  have hh := h (s/b) (p b s) (by rw [he,← Real.norm_eq_abs]; exact hS s hs)
  rw [he] at hh
  rw [dist_comm,dist_eq_norm]
  exact hh

theorem profile_tendsto {ι : Type*} {l : Filter ι} {w b : ι → ℝ} {s : ℝ}
    (p : ∀ i, Pair (w i) 0) (hb : Tendsto b l (𝓝[≠] 0))
    (hs : Tendsto (fun i => w i*b i) l (𝓝 s)) :
    Tendsto (fun i => (p i).v (b i) / (b i:ℂ)) l (𝓝 (profile s)) := by
  have he : Tendsto (fun i => (p i).v (b i) / (b i:ℂ) - profile (w i*b i)) l (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [hb.eventually (profile_uniform (|s|+1) hε),
      hs.abs.eventually (gt_mem_nhds (by linarith : |s| < |s|+1))] with i hi hi'
    rw [dist_zero_right]
    exact hi _ (p i) hi'.le
  simpa only [Function.comp_def,sub_add_cancel,zero_add] using
    he.add ((continuous_profile.tendsto s).comp hs)

/-- Closed form without division at zero frequency. -/
theorem mul_profile (s : ℝ) : (2*I*(s:ℂ)) * profile s = 1 - phase (-s) := by
  let g := fun u : ℝ => Complex.exp (I*(s:ℂ)*((u:ℂ)-1))
  have hd (u : ℝ) : HasDerivAt g ((2*I*(s:ℂ)) * (g u / 2)) u := by
    have h := ((((hasDerivAt_id' u).ofReal_comp.sub_const 1).const_mul (I*(s:ℂ))).cexp)
    refine h.congr_deriv ?_
    unfold g
    rw [Complex.ofReal_one]
    ring
  have hc : Continuous g := by unfold g; fun_prop
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun t _ => hd t) ((continuous_const.mul (hc.div_const _)).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_const_mul] at he
  have h0 : g 0 = phase (-s) := by
    unfold g Weyl.phase
    push_cast
    congr 1
    ring
  have h1 : g 1 = 1 := by simp [g]
  rw [h1,h0] at he
  exact he

theorem profile_eq {s : ℝ} (hs : s ≠ 0) :
    profile s = (1 - phase (-s)) / (2*I*(s:ℂ)) := by
  have hn : (s:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  rw [← mul_profile,mul_div_cancel_left₀ _ (mul_ne_zero (mul_ne_zero (by norm_num)
    Complex.I_ne_zero) hn)]

theorem norm_profile_tail {s : ℝ} (hs : s ≠ 0) : ‖profile s‖ ≤ 1/|s| := by
  rw [profile_eq hs,norm_div,norm_mul,norm_mul,norm_two_c,Complex.norm_I,mul_one,
    Complex.norm_real,Real.norm_eq_abs]
  refine (div_le_div_of_nonneg_right (norm_sub_le _ _) (by positivity)).trans_eq ?_
  rw [norm_one,Weyl.phase_norm]
  ring

theorem profile_sq (s : ℝ) :
    2 * s^2 * ‖profile s‖^2 = 1 - Real.cos s := by
  have he := congrArg (fun z : ℂ => ‖z‖^2) (mul_profile s)
  dsimp only at he
  rw [norm_mul,norm_mul,norm_mul,norm_two_c,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,
    mul_pow,mul_pow,sq_abs,norm_sub_sq (𝕜 := ℂ),norm_one,Weyl.phase_norm,RCLike.inner_apply,
    map_one,mul_one,mul_one,RCLike.re_to_complex,Weyl.phase,Complex.exp_ofReal_mul_I_re,Real.cos_neg] at he
  linarith only [he]

/-- An error bound for occupation probabilities before normalization. -/
theorem Pair.profile_sq_bound {w b : ℝ} (p : Pair w 0) (hb : |b| ≤ 1) :
    |‖p.v b‖^2 - b^2 * ‖profile (w*b)‖^2| ≤
      (Real.exp 2 + 1/2) * Real.exp 2 * (1+|w*b|) * |b|^3 := by
  let r := (b:ℂ) * profile (w*b)
  have hr : ‖r‖ = |b| * ‖profile (w*b)‖ := by
    rw [show r = _ from rfl,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have he : b^2 * ‖profile (w*b)‖^2 = ‖r‖^2 := by rw [hr,mul_pow,sq_abs]
  have hv := p.short_v (by norm_num) hb
  rw [sub_zero] at hv
  have hsum : ‖p.v b‖ + ‖r‖ ≤ (Real.exp 2 + 1/2)*|b| := by
    rw [hr,add_mul,mul_comm (1/2)]
    exact add_le_add hv (mul_le_mul_of_nonneg_left (norm_profile _) (abs_nonneg _))
  rw [he,sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  refine (mul_le_mul hsum ((abs_norm_sub_norm_le _ _).trans (p.profile_bound hb))
    (abs_nonneg _) (by positivity)).trans_eq ?_
  ring

#print axioms Pair.profile_sq_bound
#print axioms profile_uniform
#print axioms profile_uniform_on
#print axioms profile_tendsto
#print axioms mul_profile
#print axioms profile_eq
#print axioms norm_profile_tail
#print axioms profile_sq

end ADM.Gowdy.VolumeUV
