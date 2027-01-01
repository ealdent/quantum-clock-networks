import ClockFlow.ShiftLaw
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Two failures of identification. The algebraic filter fails at
every nonzero shift. One fixed transition can allow a nonlinear warp. -/
noncomputable section
namespace ClockFlow.Calibration
open Real

def algebraic (x : ℝ) := sinh (x/2)
def warp (x : ℝ) := 2*x+sin x

theorem covers_line {f : ℝ → ℝ} (g : Continuous f) (h : ∀ x, f (-x) = -f x)
    (p : ∀ y : ℝ, ∃ x, 0 ≤ x ∧ |y| ≤ f x) : Function.Surjective f := by
  intro y
  obtain ⟨x,k,l⟩ := p y
  have a : y ∈ Set.Icc (f (-x)) (f x) := by
    rw [h]
    exact ⟨neg_le.mp (le_trans (neg_le_abs y) l),le_trans (le_abs_self _) l⟩
  obtain ⟨u,_,b⟩ := intermediate_value_Icc (neg_le_self k) g.continuousOn a
  exact ⟨u,b⟩

theorem algebraic_rate : Rate algebraic := by
  have h : Continuous algebraic := continuous_sinh.comp (continuous_id.div_const 2)
  have q (x : ℝ) : algebraic (-x) = -algebraic x := by rw [algebraic,neg_div,sinh_neg]; rfl
  refine ⟨fun _ _ t => sinh_strictMono (div_lt_div_of_pos_right t (by norm_num)),
    h,q,covers_line h q ?_⟩
  intro y
  refine ⟨2*|y|,by positivity,?_⟩
  rw [algebraic,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact self_le_sinh_iff.mpr (abs_nonneg _)

theorem breaks {s : ℝ} (hs : s ≠ 0) : ¬Pass algebraic s := by
  intro h
  have g := h s
  unfold algebraic at g
  rw [add_div,sinh_add] at g
  have k : s/2 ≠ 0 := div_ne_zero hs (by norm_num)
  apply mul_ne_zero (sinh_ne_zero.mpr k) (sub_ne_zero.mpr (one_lt_cosh.mpr k).ne')
  linarith

theorem warp_rate : Rate warp := by
  have h : Continuous warp := (continuous_const.mul continuous_id).add continuous_sin
  have q (x : ℝ) : warp (-x) = -warp x := by rw [warp,warp,sin_neg]; ring
  refine ⟨strictMono_of_deriv_pos ?_,h,q,covers_line h q ?_⟩
  · intro x
    have d : HasDerivAt warp (2*1+cos x) x :=
      ((hasDerivAt_id' x).const_mul 2).add (hasDerivAt_sin _)
    rw [d.deriv]
    linarith [neg_one_le_cos x]
  · intro y
    refine ⟨|y|+1,by positivity,?_⟩
    unfold warp
    linarith [neg_one_le_sin (|y|+1),abs_nonneg y]

theorem warp_pass : Pass warp (2*π) := by
  intro x
  unfold warp
  rw [sin_add_two_pi,sin_two_pi]
  ring

theorem warp_fails : ¬Pass warp (π/2) := by
  intro h
  have l := h (π/2)
  unfold warp at l
  rw [add_halves,sin_pi,sin_pi_div_two] at l
  linarith

end ClockFlow.Calibration
