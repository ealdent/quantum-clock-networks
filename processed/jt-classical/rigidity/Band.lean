import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- The high-action block in the prior self-gravitating ring model.
   Its exact gravitational phase difference controls how often
   two ideal sharp readouts would disagree. -/
noncomputable section
open Real Set MeasureTheory
namespace Band

def lo : ℝ := 0.0595995
def hi : ℝ := 0.0596005
def W (j u : ℝ) := (0.16-0.016)^2/(4*j^2)-1 + 0.088*u^2 + j^2/4*u^4
def rate (j u : ℝ) := 1/√(W j u)
def phase (j : ℝ) := ∫ u in (2.25:ℝ)..2.75, rate j u
def angle := (∫ j in lo..hi, phase j)/(hi-lo)

theorem wRange (j u : ℝ) (hj : j ∈ Icc lo hi) (hu : u ∈ Icc (2.25:ℝ) 2.75) :
    0.91 ≤ W j u ∧ W j u ≤ 1.2 := by
  rcases hj with ⟨h,k⟩
  unfold lo at h
  unfold hi at k
  have jp : 0 < j := by linarith
  have jl : 0.0595995^2 ≤ j^2 := by nlinarith
  have jh : j^2 ≤ 0.0596005^2 := by nlinarith
  have al : 1.458 ≤ (0.16-0.016)^2/(4*j^2) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have ah : (0.16-0.016)^2/(4*j^2) ≤ 1.461 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have up : 0 ≤ u := by linarith [hu.1]
  have v := mul_le_mul jh (pow_le_pow_left₀ up hu.2 4) (by positivity) (by positivity)
  have vl := mul_le_mul jl (pow_le_pow_left₀ (by norm_num) hu.1 4) (by positivity) (by positivity)
  unfold W
  constructor <;> nlinarith [hu.1,hu.2]

theorem rateRange (j u : ℝ) (hj : j ∈ Icc lo hi) (hu : u ∈ Icc (2.25:ℝ) 2.75) :
    0.9 ≤ rate j u ∧ rate j u ≤ 1.05 := by
  obtain ⟨hl,hh⟩ := wRange j u hj hu
  have hp : 0 < √(W j u) := Real.sqrt_pos.mpr (by linarith)
  have hs := Real.sq_sqrt (show 0 ≤ W j u by linarith)
  unfold rate
  rw [le_div_iff₀ hp, div_le_iff₀ hp]
  constructor <;> nlinarith

theorem integrate (f : ℝ → ℝ) (a b x y : ℝ) (h : a ≤ b)
    (hf : IntervalIntegrable f volume a b)
    (bounds : ∀ t ∈ Icc a b, x ≤ f t ∧ f t ≤ y) :
    (b-a)*x ≤ (∫ t in a..b, f t) ∧ (∫ t in a..b, f t) ≤ (b-a)*y := by
  have l := intervalIntegral.integral_mono_on h
    (intervalIntegrable_const (c:=x)) hf (fun t ht => (bounds t ht).1)
  have r := intervalIntegral.integral_mono_on h hf
    (intervalIntegrable_const (c:=y)) (fun t ht => (bounds t ht).2)
  simpa only [intervalIntegral.integral_const,smul_eq_mul] using And.intro l r

theorem phaseRange (j : ℝ) (hj : j ∈ Icc lo hi) :
    0.45 ≤ phase j ∧ phase j ≤ 0.525 := by
  have hc : ContinuousOn (rate j) (uIcc (2.25:ℝ) 2.75) := by
    apply ContinuousOn.div continuousOn_const _ (fun x hx => ?_)
    · unfold W
      fun_prop
    · rw [uIcc_of_le (by norm_num : (2.25:ℝ) ≤ 2.75)] at hx
      exact (Real.sqrt_pos.mpr (by linarith [(wRange j x hj hx).1])).ne'
  have h := integrate _ _ _ 0.9 1.05 (by norm_num) (hc.intervalIntegrable)
    (fun t ht => rateRange j t hj ht)
  unfold phase
  constructor <;> linarith

theorem angleRange : 0.45 ≤ angle ∧ angle ≤ 0.525 := by
  have h : lo < hi := by norm_num [lo,hi]
  have hin : IntervalIntegrable phase volume lo hi := by
    let ext := fun j u => 1 / √(max 0.91 (W (max lo j) u))
    have he : Continuous (Function.uncurry ext) := by
      change Continuous (fun p : ℝ × ℝ => 1 / √(max 0.91 (W (max lo p.1) p.2)))
      apply Continuous.div continuous_const _ (fun _ => (Real.sqrt_pos.mpr
        (lt_of_lt_of_le (by norm_num : (0:ℝ) < 0.91) (le_max_left _ _))).ne')
      have hk (p : ℝ × ℝ) : 4 * (max lo p.1)^2 ≠ 0 := by
        have hp := lt_of_lt_of_le (by norm_num [lo] : 0 < lo) (le_max_left lo p.1)
        positivity
      unfold W
      fun_prop (disch := exact hk)
    have hc := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f:=ext) he 2.25 2.75 (μ:=volume)
    apply ContinuousOn.intervalIntegrable
    apply hc.continuousOn.congr
    intro j hj
    rw [uIcc_of_le h.le] at hj
    unfold phase
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (by norm_num : (2.25:ℝ) ≤ 2.75)] at hu
    dsimp [ext, rate]
    rw [max_eq_right hj.1, max_eq_right (wRange j u hj hu).1]
  have r := integrate phase _ _ _ _ h.le hin phaseRange
  unfold angle
  rw [le_div_iff₀ (sub_pos.mpr h), div_le_iff₀ (sub_pos.mpr h)]
  constructor <;> linarith

/-- Two equatorial Pauli signs give this mismatch for either sharp value. -/
theorem chord (x y : ℝ) :
    ((cos x - cos y)^2 + (sin x - sin y)^2)/4 = sin ((x-y)/2)^2 := by
  rw [cos_sub_cos, sin_sub_sin]
  linear_combination sin ((x-y)/2)^2 * sin_sq_add_cos_sq ((x+y)/2)

theorem loss (other : ℝ) :
    0.024 < (sin (angle/2)^2+sin (other/2)^2)/2 := by
  have h := angleRange
  have hp : 0 ≤ angle/2 := by linarith
  have hu : angle/2 ≤ 0.263 := by linarith
  have hin : |angle/2| ≤ 1 := by rw [abs_of_nonneg hp]; linarith
  have hs := neg_le_of_abs_le (Real.sin_bound hin)
  rw [abs_of_nonneg hp] at hs
  have z : 0.221 ≤ sin (angle/2) := by
    linarith [pow_le_pow_left₀ hp hu 3, pow_le_pow_left₀ hp hu 4]
  nlinarith [sq_nonneg (sin (other/2))]

#print axioms wRange
#print axioms rateRange
#print axioms integrate
#print axioms phaseRange
#print axioms angleRange
#print axioms chord
#print axioms loss
end Band
