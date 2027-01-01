import SliceWeylProbeCombine

/-! # Nonnegativity of the explicit spatial probe -/

noncomputable section
namespace ADM.Slice.Tidal.Smear
open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate InnerProductSpace
open WaveSharp
open AddCircle
variable {δ ε : ℝ}
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 1000000

open Scalar (sincTime)
namespace Probe

/-- The autocorrelation of two translated nonnegative boxes is nonnegative. -/
private theorem boxes (r : ℝ) (x : CircleT) : 0 ≤ (⟪smeared r 0,smeared r x⟫_ℂ).re := by
  have he : (∫ z, (⟪smeared r 0 z,smeared r x z⟫_ℂ).re ∂μ) =
      (⟪smeared r 0,smeared r x⟫_ℂ).re := by
    rw [MeasureTheory.L2.inner_def]
    exact integral_re (MeasureTheory.L2.integrable_inner (𝕜:=ℂ) (smeared r 0) (smeared r x))
  rw [← he]
  apply integral_nonneg_of_ae
  filter_upwards [smeared_ae r 0,smeared_ae r x] with z hx hy
  change 0 ≤ (⟪smeared r 0 z,smeared r x z⟫_ℂ).re
  rw [hx,hy,box,box]
  simp only [indicator]
  split_ifs
  · rw [RCLike.inner_apply,Complex.conj_ofReal,← Complex.ofReal_mul,Complex.ofReal_re]
    exact mul_self_nonneg _
  all_goals simp

theorem initial (r x : ℝ) : 0 ≤ (∑' n : ℤ, (weight r n:ℂ) * phase (n*x)).re := by
  have h := (correlation r (x:CircleT)).congr_fun
    (g:=fun n : ℤ => (weight r n:ℂ) * phase (n*x)) fun n => by rw [fourier_real,mul_comm]
  rw [h.tsum_eq]
  exact boxes r _

variable {a : ℤ → ℂ}

private theorem shifted (ha : Summable a) (x : ℝ) :
    Summable (fun n : ℤ => a n * phase (n*x)) := by
  refine Summable.of_norm_bounded ha.norm fun n => ?_
  rw [norm_mul,phase_norm,mul_one]

private theorem half_sum (u v : ℝ) :
    phase (u+v) + phase (u-v) = phase u * (Real.cos v : ℂ) * 2 := by
  rw [sub_eq_add_neg,phase_add,phase_add,phase_neg,← mul_add,Complex.add_conj,
    show (phase v).re = Real.cos v from Complex.exp_ofReal_mul_I_re v,Complex.ofReal_mul,Complex.ofReal_ofNat]
  ring

private theorem twin (ha : Summable a) (x t : ℝ) :
    (∑' n : ℤ, a n * phase (n*(x+t))) + (∑' n : ℤ, a n * phase (n*(x-t))) =
      (∑' n : ℤ, a n * phase (n*x) * (Real.cos (|(n:ℝ)| * t):ℂ)) * 2 := by
  rw [← (shifted ha _).tsum_add (shifted ha _),← tsum_mul_right]
  refine tsum_congr fun n => ?_
  have hc : Real.cos (|(n:ℝ)| * t) = Real.cos (n*t) := by
    rcases le_total 0 (n:ℝ) with hn|hn
    · rw [abs_of_nonneg hn]
    · rw [abs_of_nonpos hn,neg_mul,Real.cos_neg]
  rw [hc,mul_add (n:ℝ),mul_sub (n:ℝ),← mul_add,half_sum]
  ring

/-- Averaging on arcs by the sinc multiplier preserves positivity. The
derivative of the unnormalized average is a sum of two endpoint values. -/
theorem window_positive (ha : Summable a)
    (hh : ∀ x : ℝ, 0 ≤ (∑' n : ℤ, a n * phase (n*x)).re)
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    0 ≤ (∑' n : ℤ, a n * (window t n:ℂ) * phase (n*x)).re := by
  let g (s : ℝ) := (∑' n : ℤ, a n * phase (n*x) * (sincTime |(n:ℝ)| s:ℂ)).re
  have hd (s : ℝ) : HasDerivAt g
      (∑' n : ℤ, a n * phase (n*x) * (Real.cos (|(n:ℝ)| * s):ℂ)).re s :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt s
      (Scalar.kernel_deriv (shifted ha x) (fun n => |(n:ℝ)|) s)
  have hm : Monotone g := by
    refine monotone_of_deriv_nonneg (fun s => (hd s).differentiableAt) fun s => ?_
    rw [(hd s).deriv]
    have h := congrArg Complex.re (twin ha x s)
    simp only [Complex.add_re,Complex.mul_re,Complex.re_ofNat,Complex.im_ofNat,
      mul_zero,sub_zero] at h
    linarith only [hh (x+s),hh (x-s),h]
  have hg : g 0 = 0 := by simp [g,sincTime]
  have he : g t = (∑' n : ℤ, a n * (window t n:ℂ) * phase (n*x)).re * t := by
    have hi (n : ℤ) :
        a n * phase (n*x) * (sincTime |(n:ℝ)| t:ℂ) =
        a n * (window t n:ℂ) * phase (n*x) * t := by
      rw [Scalar.sincTime_eq,window,Complex.ofReal_mul]
      ring
    simp only [g,hi,tsum_mul_right,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,sub_zero]
  exact nonneg_of_mul_nonneg_left (he ▸ (hg ▸ hm ht.le)) ht

theorem windows (ha : Summable a)
    (hh : ∀ x : ℝ, 0 ≤ (∑' n : ℤ, a n * phase (n*x)).re)
    {t : ℝ} (ht : 0 < t) (j : ℕ) (x : ℝ) :
    0 ≤ (∑' n : ℤ, a n * (window t n:ℂ)^j * phase (n*x)).re := by
  induction j generalizing x with
  | zero => simpa only [pow_zero,mul_one] using hh x
  | succ j ih =>
    simpa only [pow_succ,← mul_assoc] using window_positive (window_summable ha t j) ih ht x

end Probe

theorem profile_nonnegative (hd : 0 < δ) (hu : δ ≤ 1) (x : CircleT) :
    0 ≤ (profile hd hu).probe x := by
  obtain ⟨r,rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [Profile.probe,Profile.spatial_real]
  have hs := (weight_sum (show 0 < δ/2 by positivity) (by linarith)).summable
  simpa only [profile,coefficient,Complex.ofReal_mul,Complex.ofReal_pow] using
    Probe.windows (Complex.summable_ofReal.mpr hs) (Probe.initial (δ/2))
      (show 0 < δ/4 by positivity) 4 r

#print axioms Probe.initial
#print axioms Probe.window_positive
#print axioms profile_nonnegative
end ADM.Slice.Tidal.Smear
