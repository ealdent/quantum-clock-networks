import SliceWaveSharpModes
/-! # Exact causal zeros for the partially transformed massive commutator -/
noncomputable section
namespace ADM.Slice.WaveSharp
open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate InnerProductSpace
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 1000000

open ADM.Cone ADM.Cone.KG
variable {δ μ₀ x t : ℝ}

theorem interval_chord (h : δ + |t|/2 < |Real.sin (x/2)|)
    {z : ℝ} (hz : z ∈ Icc (x-|t|) (x+|t|)) : δ < |Real.sin (z/2)| := by
  have hw : |x-z| ≤ |t| := abs_le.mpr ⟨by linarith [hz.2],by linarith [hz.1]⟩
  have he : |Real.sin (x/2)| ≤ |Real.sin (z/2)| + |x-z|/2 := by
    conv_lhs => rw [show x/2 = z/2 + (x-z)/2 by ring,Real.sin_add]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    · rw [abs_mul]
      have h₀ := Real.abs_sin_le_abs (x:=(x-z)/2)
      rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at h₀
      exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans h₀
  linarith

/-- On a fixed cone, the velocity data control the value continuously.
    The constant can depend on the transverse Fourier frequencies. -/
theorem velocity_control (μ₀ x t : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : ℝ → ℂ) (a : ℝ), 0 ≤ a →
      (∀ z ∈ Icc (x-|t|) (x+|t|), ‖f z‖ ≤ a) →
      ‖evolution 1 (fun _ => μ₀) 0 f (t,x)‖ ≤ K*a := by
  let b := x - |t|
  let r := 2*|t|
  let C := 1 + ‖1 / (2 * (1:ℂ))‖ * 1 * r
  let P := coefficient 1 (fun _ => μ₀)
  obtain ⟨K,hK,hk⟩ := Front.relative_bound r C (norm_nonneg ((μ₀:ℂ)/(4*(1:ℂ)^2)))
  refine ⟨K,hK,fun f a ha hf => ?_⟩
  have he : b + r = x + |t| := by unfold b r; ring
  have hp : Bound b (b+r) ‖(μ₀:ℂ)/(4*(1:ℂ)^2)‖ P := by
    intro _ _ _ _
    simp only [P,coefficient,Complex.ofReal_one,le_refl]
  have hg : Bound b (b+r) (C*a) (data 1 0 f) := by
    have hh := Front.data_bound 1 (a:=b) (b:=b+r) (g:=0) (h:=f) zero_le_one ha
      (fun _ _ => by simpa using ha) (fun z hz => by
        rw [he] at hz
        rw [one_mul]
        exact hf z hz)
    rw [add_sub_cancel_left] at hh
    exact hh
  obtain ⟨h₁,h₂⟩ := null_mem 1 t x
  rw [one_mul] at h₁ h₂
  exact hk b a P _ ha hp hg _ (by rw [he];exact h₁) _ (by rw [he];exact h₂)

/-- Each partial sum is an actual Klein–Gordon solution. Uniform convergence
    is used only on the initial interval and no infinite sum is differentiated. -/
theorem causal_line (hd : 0 < δ) (hu : δ ≤ 1) (hμ : 0 < μ₀)
    (h : δ + |t|/2 < |Real.sin (x/2)|) :
    HasSum (fun n : ℤ => (waveTime (lineFreq μ₀ n) t : ℂ) *
        (phase (n*x) * (weight δ n:ℂ))) 0 := by
  let f (n : ℤ) (z : ℝ) := phase (n*z) * (weight δ n:ℂ)
  have hs := tendstoUniformly_tsum (f:=f) (weight_sum hd hu).summable
    (fun n z => by unfold f; rw [norm_mul,phase_norm,one_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (weight_pos _ _)])
  obtain ⟨K,hK,hk⟩ := velocity_control μ₀ x t
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hp : 0 < K+1 := by positivity
  filter_upwards [Metric.tendstoUniformly_iff.mp hs _ (div_pos he hp)] with S hS
  have he' (z : ℝ) (hz : z ∈ Icc (x-|t|) (x+|t|)) :
      ‖∑ n ∈ S, f n z‖ ≤ ε/(K+1) := by
    have hw : ∑' n, f n z = 0 := (corr_zero (interval_chord h hz)).tsum_eq
    specialize hS z
    rw [hw,dist_zero_left] at hS
    exact hS.le
  have hb := hk _ _ (div_pos he hp).le he'
  rw [show (fun z => ∑ n ∈ S, f n z) =
    (fun z => ∑ n ∈ S, phase (n*z) * (weight δ n:ℂ)) from rfl,← finite_wave hμ] at hb
  rw [dist_zero_right]
  refine hb.trans_lt ?_
  rw [← mul_div_assoc,div_lt_iff₀ hp]
  nlinarith only [he]

#print axioms interval_chord
#print axioms velocity_control
#print axioms causal_line
end ADM.Slice.WaveSharp
