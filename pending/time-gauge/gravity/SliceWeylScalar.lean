import SliceWeylScalarCone
import Mathlib.Analysis.Calculus.SmoothSeries

/-! # The cosine companion by differentiation away from the light cone -/

noncomputable section
namespace ADM.Slice.Tidal.Scalar
open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate InnerProductSpace
open WaveSharp
open LocalAction.Torus (chord chord_gt_iff)
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 1000000

theorem sincTime_deriv (w t : ℝ) :
    HasDerivAt (sincTime w) (Real.cos (w*t)) t := by
  unfold sincTime
  by_cases hw : w = 0
  · subst w
    simpa using hasDerivAt_id' t
  have h := ((Real.hasDerivAt_sin (w*t)).comp t ((hasDerivAt_id' t).const_mul w)).div_const w
  simp only [mul_one,mul_div_cancel_right₀ _ hw] at h
  simpa only [if_neg hw,Function.comp_def] using h

section
variable {ι : Type} {b : ι → ℂ}

theorem cosine_sum (hb : Summable b) (w : ι → ℝ) (t : ℝ) :
    Summable (fun k => b k * (Real.cos (w k * t) : ℂ)) := by
  refine Summable.of_norm_bounded hb.norm ?_
  intro k
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)

/-- Absolute summability suffices. The derivative has an envelope independent of frequency. -/
theorem kernel_deriv (hb : Summable b) (w : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun v => ∑' k, b k * (sincTime (w k) v : ℂ))
      (∑' k, b k * (Real.cos (w k * t) : ℂ)) t := by
  refine hasDerivAt_tsum (g:=fun k v => b k * (sincTime (w k) v : ℂ))
    (g':=fun k v => b k * (Real.cos (w k * v) : ℂ)) (y₀:=0) hb.norm
    (fun k v => (sincTime_deriv (w k) v).ofReal_comp.const_mul (b k)) ?_ ?_ t
  · intro k v
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)
  · simp [sincTime]
    exact summable_zero

theorem cos_of_zero (hb : Summable b) (w : ι → ℝ) {t : ℝ}
    (hz : ∀ᶠ v in 𝓝 t, HasSum (fun k => b k * (sincTime (w k) v : ℂ)) 0) :
    HasSum (fun k => b k * (Real.cos (w k * t) : ℂ)) 0 := by
  have he : (fun v => ∑' k, b k * (sincTime (w k) v : ℂ)) =ᶠ[𝓝 t] fun _ => 0 :=
    hz.mono fun _ h => h.tsum_eq
  have hd := (hasDerivAt_const t (0:ℂ)).congr_of_eventuallyEq he
  exact (cosine_sum hb w t).hasSum_iff.mpr ((kernel_deriv hb w t).unique hd)

end

variable {δ t μ : ℝ}

private theorem with_phase {ι : Type} {b : ι → ℂ} (hb : Summable b) (v : ι → ℝ) :
    Summable (fun k => b k * phase (v k)) := by
  refine Summable.of_norm_bounded hb.norm ?_
  intro k
  rw [norm_mul,phase_norm,mul_one]

theorem cos_line {a : ℤ → ℂ} {x : ℝ} (ha : Summable a)
    (hz : ∀ z : ℝ, δ < |Real.sin (z/2)| → ∑' n : ℤ, a n * phase (n*z) = 0)
    (hμ : 0 ≤ μ) (h : δ + |t|/2 < |Real.sin (x/2)|) :
    HasSum (fun n : ℤ => a n * phase (n*x) * (Real.cos (lineFreq μ n * t) : ℂ)) 0 := by
  refine cos_of_zero (with_phase ha (fun n => n*x)) (lineFreq μ) ?_
  have he : ∀ᶠ v in 𝓝 t, δ + |v|/2 < |Real.sin (x/2)| :=
    (show Continuous (fun v : ℝ => δ + |v|/2) by fun_prop).continuousAt.eventually
      (gt_mem_nhds h)
  exact he.mono fun _ hv => causal_line ha hz hμ hv

variable {x y : X} {a : Fin 3 → ℤ → ℂ}

theorem cos_axes_sum (ha : ∀ i, Summable (a i)) (t : ℝ) (x : X) :
    Summable (fun k : Momentum => (∏ i, a i (k i)) * phase (angle k x) *
      (Real.cos (omega k * t) : ℂ)) :=
  cosine_sum (with_phase (product_sum ha) (fun k => angle k x)) omega t

theorem cos_axes (ha : ∀ i, Summable (a i))
    (hz : ∀ i (z : ℝ), δ < |Real.sin (z/2)| → ∑' n : ℤ, a i n * phase (n*z) = 0)
    (h : δ + |t|/2 < chord x y) :
    HasSum (fun k : Momentum => (∏ i, a i (k i)) * phase (angle k (x-y)) *
      (Real.cos (omega k * t) : ℂ)) 0 := by
  refine cos_of_zero (with_phase (product_sum ha) (fun k => angle k (x-y))) omega ?_
  have he : ∀ᶠ v in 𝓝 t, δ + |v|/2 < chord x y :=
    (show Continuous (fun v : ℝ => δ + |v|/2) by fun_prop).continuousAt.eventually
      (gt_mem_nhds h)
  exact he.mono fun _ hv => cone_axes ha hz hv

theorem cos_zero {a : ℤ → ℂ} (ha : Summable a)
    (hz : ∀ z : ℝ, δ < |Real.sin (z/2)| → ∑' n : ℤ, a n * phase (n*z) = 0)
    (h : δ + |t|/2 < chord x y) :
    HasSum (fun k : Momentum => (∏ i, a (k i)) * phase (angle k (x-y)) *
      (Real.cos (omega k * t) : ℂ)) 0 :=
  cos_axes (a:=fun _ => a) (fun _ => ha) (fun _ => hz) h

#print axioms sincTime_deriv
#print axioms kernel_deriv
#print axioms cos_of_zero
#print axioms cos_line
#print axioms cos_axes
#print axioms cos_zero
end ADM.Slice.Tidal.Scalar
