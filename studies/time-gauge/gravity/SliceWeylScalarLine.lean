import SliceWaveSharpCone

/-! # Causality for absolutely summable arbitrary Fourier data, including zero mass -/

noncomputable section
namespace ADM.Slice.Tidal.Scalar
open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate InnerProductSpace
open WaveSharp
open LocalAction.Torus (chord chord_gt_iff)
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 1000000

variable {δ μ x t : ℝ} {a : ℤ → ℂ}

/-- The velocity multiplier, retaining the zero frequency. -/
def sincTime (w t : ℝ) : ℝ := if w = 0 then t else Real.sin (w*t) / w

@[simp] theorem sincTime_zero (t : ℝ) : sincTime 0 t = t := by simp [sincTime]

theorem sincTime_eq (w t : ℝ) : sincTime w t = t * Real.sinc (w*t) := by
  by_cases hw : w = 0
  · simp [hw]
  by_cases ht : t = 0
  · simp [sincTime,ht]
  rw [sincTime,if_neg hw,Real.sinc_of_ne_zero (mul_ne_zero hw ht)]
  field_simp

theorem sincTime_bound (w t : ℝ) : |sincTime w t| ≤ |t| := by
  rw [sincTime_eq,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sinc_le_one _)

theorem sincTime_continuous : Continuous (fun p : ℝ × ℝ => sincTime p.1 p.2) := by
  simp_rw [sincTime_eq]
  exact continuous_snd.mul (Real.continuous_sinc.comp (continuous_fst.mul continuous_snd))

/-- Positive effective mass. Uniformly approximate the initial data on the past interval;
only the finite waves are differentiated. -/
private theorem massive (ha : Summable a)
    (hz : ∀ z : ℝ, δ < |Real.sin (z/2)| → ∑' n : ℤ, a n * phase (n*z) = 0)
    (hμ : 0 < μ) (h : δ + |t|/2 < |Real.sin (x/2)|) :
    HasSum (fun n : ℤ => a n * phase (n*x) * (sincTime (lineFreq μ n) t : ℂ)) 0 := by
  let f (n : ℤ) (z : ℝ) := phase (n*z) * a n
  have hs := tendstoUniformly_tsum (f:=f) ha.norm
    (fun n z => by unfold f; rw [norm_mul,phase_norm,one_mul])
  obtain ⟨K,hK,hk⟩ := velocity_control μ x t
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hp : 0 < K+1 := by positivity
  filter_upwards [Metric.tendstoUniformly_iff.mp hs _ (div_pos he hp)] with S hS
  have he' (z : ℝ) (hz' : z ∈ Icc (x-|t|) (x+|t|)) :
      ‖∑ n ∈ S, f n z‖ ≤ ε/(K+1) := by
    have hw : ∑' n, f n z = 0 :=
      (tsum_congr (fun n : ℤ => mul_comm (phase (n*z)) (a n))).trans (hz z (interval_chord h hz'))
    specialize hS z
    rw [hw,dist_zero_left] at hS
    exact hS.le
  have hb := hk _ _ (div_pos he hp).le he'
  rw [show (fun z => ∑ n ∈ S, f n z) = (fun z => ∑ n ∈ S, phase (n*z) * a n) from rfl,
    ← finite_wave hμ] at hb
  have hi (n : ℤ) : a n * phase (n*x) * (sincTime (lineFreq μ n) t : ℂ) =
      mode (lineFreq μ n) n (a n) (t,x) := by
    rw [sincTime,if_neg (lineFreq_pos hμ n).ne',mul_comm (a n),mul_comm]
    rfl
  rw [dist_zero_right,Finset.sum_congr rfl (fun n _ => hi n)]
  refine hb.trans_lt ?_
  rw [← mul_div_assoc,div_lt_iff₀ hp]
  nlinarith only [he]

/-- Extend to zero effective mass by continuity in the squared mass.
The n=0 contribution tends to t times the constant Fourier coefficient. -/
theorem causal_line (ha : Summable a)
    (hz : ∀ z : ℝ, δ < |Real.sin (z/2)| → ∑' n : ℤ, a n * phase (n*z) = 0)
    (hμ : 0 ≤ μ) (h : δ + |t|/2 < |Real.sin (x/2)|) :
    HasSum (fun n : ℤ => a n * phase (n*x) * (sincTime (lineFreq μ n) t : ℂ)) 0 := by
  let f (n : ℤ) (r : ℝ) := a n * phase (n*x) * (sincTime (lineFreq r n) t : ℂ)
  have hb (n : ℤ) (r : ℝ) : ‖f n r‖ ≤ ‖a n‖ * |t| := by
    unfold f
    rw [norm_mul,norm_mul,phase_norm,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (sincTime_bound _ _) (norm_nonneg _)
  have hc : Continuous (fun r => ∑' n, f n r) := by
    refine continuous_tsum (f:=f) (fun n => ?_) (ha.norm.mul_right |t|) hb
    exact continuous_const.mul (Complex.continuous_ofReal.comp (sincTime_continuous.comp
      ((show Continuous (fun r => lineFreq r n) by unfold lineFreq; fun_prop).prodMk continuous_const)))
  have hs : Summable (fun n => f n μ) :=
    Summable.of_norm_bounded (ha.norm.mul_right |t|) fun n => hb n μ
  apply hs.hasSum_iff.mpr
  have he : (fun r => ∑' n, f n r) =ᶠ[𝓝[>] μ] fun _ => 0 := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (massive ha hz (lt_of_le_of_lt hμ hr) h).tsum_eq
  exact tendsto_nhds_unique (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' he.symm)

#print axioms sincTime_bound
#print axioms sincTime_continuous
#print axioms causal_line
end ADM.Slice.Tidal.Scalar
