import ModularTime.DetuneTree

noncomputable section
namespace ModularTime.Detune
open scoped ComplexConjugate

namespace Policy

/-- Distance over the whole tree with a budget on the sum of squared
half phases and on the square of the final accumulated half phase. -/
theorem estimate {P : Policy} {s q z : ℝ} (p : P.permits s q z) (A B : ℂ) :
    P.loss A B ≤ 2*‖A-φ (-s)*B‖^2+q*(‖A‖^2+‖B‖^2)+2*z*‖B‖^2 := by
  induction P generalizing s q A B with
  | stop =>
    obtain ⟨h,m⟩ := p
    rw [loss]
    linarith [remove_phase s A B,mul_le_mul_of_nonneg_right m (sq_nonneg ‖B‖),
      mul_nonneg h (add_nonneg (sq_nonneg ‖A‖) (sq_nonneg ‖B‖))]
  | ask Z W t l r left right =>
    obtain ⟨h,w,x,y⟩ := p
    rw [loss]
    apply (add_le_add (left x _ _) (right y _ _)).trans
    have d : ‖plus Z W*A‖^2+‖minus Z W*A‖^2=‖A‖^2 :=
      split Z W A h w
    have e : ‖plus (φ (2*t)*Z) W*B‖^2 + ‖minus (φ (2*t)*Z) W*B‖^2=‖B‖^2 :=
      split _ W B (by simp [h]) w
    have g := node Z W A B h w s t
    linarith only [g,congrArg ((q-t^2)*·) d,congrArg ((q-t^2+2*z)*·) e]

theorem calibrated {P : Policy} {q z : ℝ} (p : P.permits 0 q z) :
    P.loss 1 1 ≤ 2*q+2*z := by
  have x := estimate p 1 1
  simp at x
  linarith

end Policy

end ModularTime.Detune

