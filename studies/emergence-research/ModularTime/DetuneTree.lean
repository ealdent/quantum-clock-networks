import ModularTime.DetuneLocal

noncomputable section
namespace ModularTime.Detune
open scoped ComplexConjugate

theorem chord (u : ℝ) : ‖φ u-1‖^2 ≤ u^2 := by
  have x : Complex.normSq (φ u)=1 := by rw [← Complex.sq_norm,magnitude,one_pow]
  rw [Complex.sq_norm,Complex.normSq_sub,x,map_one,map_one,mul_one,
    show (φ u).re=Real.cos u from Complex.exp_ofReal_mul_I_re _]
  linarith [Real.one_sub_sq_div_two_le_cos (x:=u)]

theorem remove_phase (s : ℝ) (A B : ℂ) :
    ‖A-B‖^2 ≤ 2*‖A-φ (-s)*B‖^2+2*s^2*‖B‖^2 := by
  have t : ‖A-B‖ ≤ ‖A-φ (-s)*B‖+‖φ (-s)-1‖*‖B‖ := by
    rw [← norm_mul,sub_mul,one_mul]
    simpa only [sub_add_sub_cancel] using norm_add_le (A-φ (-s)*B) (φ (-s)*B-B)
  have z := pow_le_pow_left₀ (norm_nonneg _) t 2
  have y := mul_le_mul_of_nonneg_right (chord (-s)) (sq_nonneg ‖B‖)
  nlinarith [sq_nonneg (‖A-φ (-s)*B‖-‖φ (-s)-1‖*‖B‖)]

/-- Each branch chooses its own phases. The parameter t at a node is
half the physical detuning phase on that branch. -/
inductive Policy
  | stop
  | ask (Z W : ℂ) (t : ℝ) (yes no : Policy)

namespace Policy

def permits : Policy → ℝ → ℝ → ℝ → Prop
  | .stop, s, q, z => 0 ≤ q ∧ s^2 ≤ z
  | .ask Z W t l r, s, q, z =>
      ‖Z‖=1 ∧ ‖W‖=1 ∧ l.permits (s+t) (q-t^2) z ∧ r.permits (s+t) (q-t^2) z

def loss : Policy → ℂ → ℂ → ℝ
  | .stop, A, B => ‖A-B‖^2
  | .ask Z W t l r, A, B =>
      l.loss (plus Z W*A) (plus (φ (2*t)*Z) W*B) +
      r.loss (minus Z W*A) (minus (φ (2*t)*Z) W*B)

end Policy

end ModularTime.Detune

