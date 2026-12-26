import ClockFlow.CirclePoint

/-! A single independent transition imposes a translation equation.
No additive property of the clock rate is assumed. -/
noncomputable section
namespace ClockFlow.Calibration
open Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {U X : E ≃ₗᵢ[ℂ] E} {e : E}

structure Rate (f : ℝ → ℝ) : Prop where
  mono : StrictMono f
  cont : Continuous f
  odd : ∀ x, f (-x) = -f x
  onto : Function.Surjective f

variable {f : ℝ → ℝ} {s : ℝ}

theorem Rate.origin (h : Rate f) : f 0 = 0 := by
  have j := h.odd 0
  rw [neg_zero] at j
  linarith

structure Experiment (U X : E ≃ₗᵢ[ℂ] E) (e : E) (f : ℝ → ℝ) (s : ℝ)
     : Prop extends Test U X e where
  pin : Point U X e 1 1
  spectrum : ∀ x : ℝ, Point U X e (phase (f x)) (phase (f (x+s)))

def Pass (f : ℝ → ℝ) (s : ℝ) := ∀ x, f (x+s) = f x + f s

theorem Experiment.translate (h : Experiment U X e f s) (g : Rate f) : Pass f s := by
  by_cases v : s = 0
  · subst s
    intro x
    rw [add_zero,g.origin,add_zero]
  obtain ⟨c,r,t⟩ := h.toTest.relation h.pin
  have a (x : ℝ) := clear_phases (t _ _ (h.spectrum x))
  have at0 := a 0
  have ats := a (-s)
  rw [zero_add,g.origin,ofReal_zero,mul_zero,zero_sub] at at0
  rw [neg_add_cancel,g.origin,ofReal_zero,mul_zero,sub_zero,g.odd,ofReal_neg] at ats
  have eq : c = r := by
    apply mul_right_cancel₀ (mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr (by rw [← g.origin]; exact g.mono.injective.ne v)))
    linear_combination at0 - ats
  subst r
  have nc : 1-c ≠ 0 := by
    intro he
    rw [← sub_eq_zero.mp he] at at0
    norm_num at at0
  intro x
  apply ofReal_injective
  rw [ofReal_add]
  apply mul_left_cancel₀ (mul_ne_zero I_ne_zero nc)
  linear_combination at0 - a x

end ClockFlow.Calibration
