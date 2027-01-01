import SliceFormBase

/-! # Exact cancellation for inverse pulses without differentiating either pulse orbit -/
noncomputable section
namespace ADM.Slice.GroupLaw
open Filter Set MeasureTheory Pair
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1050000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {U : ℝ → Op E} {W R : Op E}
namespace Balance

def phase (U : ℝ → Op E) (x : E) (t : ℝ) : ℝ := (⟪x,U t x⟫_ℂ).im

def change (U : ℝ → Op E) (W R : Op E) (x : E) (t : ℝ) : ℝ :=
  phase U (W x) t + phase U (R x) t - 2 * phase U x t

def kickBack (U : ℝ → Op E) (W R : Op E) (t : ℝ) : Op E :=
  R * (U (-t) * W * U t) - U (-t) * W * U t * R

def first (U : ℝ → Op E) (W R : Op E) (x : E) (t : ℝ) : E :=
  R (U (-t) (W (U t x))) - x

def second (U : ℝ → Op E) (W R : Op E) (x : E) (t : ℝ) : E :=
  R (U t (W x)) - x

private theorem pulse_left (hw : Pulse W R) (x y : E) :
    ⟪R x,y⟫_ℂ = ⟪x,W y⟫_ℂ := by
  rw [← hw.inner (R x),← ContinuousLinearMap.mul_apply,hw.right,ContinuousLinearMap.one_apply]

private theorem pulse_right (hw : Pulse W R) (x y : E) :
    ⟪x,R y⟫_ℂ = ⟪W x,y⟫_ℂ := by
  rw [← hw.inner x (R y),← ContinuousLinearMap.mul_apply,hw.right,ContinuousLinearMap.one_apply]

theorem group_norm (hu : GroupLaw U) (t : ℝ) (x : E) : ‖U t x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜:=ℂ),hu.inner,← norm_eq_sqrt_re_inner]

theorem pulse_norm (hw : Pulse W R) (x : E) : ‖W x‖ = ‖x‖ ∧ ‖R x‖ = ‖x‖ := by
  have h (y : E) : ‖W y‖ = ‖y‖ := by
    rw [norm_eq_sqrt_re_inner (𝕜:=ℂ),hw.inner,← norm_eq_sqrt_re_inner]
  refine ⟨h x,?_⟩
  rw [← h (R x),← ContinuousLinearMap.mul_apply,hw.right,ContinuousLinearMap.one_apply]

/-- Both differences of the undisturbed orbit are explicit factors.
The only leftover term samples the operator commutator in Quiet. -/
theorem identity (hu : GroupLaw U) (hw : Pulse W R) (x : E) (t : ℝ) :
    change U W R x t =
      (⟪U (-t) x - x,first U W R x t⟫_ℂ).im +
      (⟪second U W R x t,U t x - x⟫_ℂ).im -
      (⟪U (-t) x,kickBack U W R t x⟫_ℂ).im := by
  have h₁ : ⟪x,R (U (-t) (W (U t x)))⟫_ℂ = ⟪R (U t (W x)),U t x⟫_ℂ := by
    rw [pulse_right hw,pulse_left hw,← hu.reverse_inner (-t),neg_neg]
  have h₂ : (⟪R (U t (W x)),x⟫_ℂ).im = -(⟪W x,U t (W x)⟫_ℂ).im := by
    rw [pulse_left hw,← inner_conj_symm,Complex.conj_im]
  have h₃ : ⟪U (-t) x,U (-t) (W (U t (R x)))⟫_ℂ = ⟪R x,U t (R x)⟫_ℂ := by
    rw [hu.inner,pulse_left hw]
  have h₄ : (⟪x,x⟫_ℂ).im = 0 := inner_self_im (𝕜:=ℂ) x
  simp only [change,phase,first,second,kickBack,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.mul_apply,inner_sub_left,inner_sub_right,Complex.sub_im]
  rw [h₁,h₂,h₃,h₄,hu.reverse_inner t x x]
  ring

#print axioms pulse_norm
#print axioms identity
end Balance
end ADM.Slice.GroupLaw
