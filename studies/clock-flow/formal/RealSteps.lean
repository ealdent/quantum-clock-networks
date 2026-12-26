import ClockFlow.EnergyBudget

/-! Quantitative conclusion from the one-sided survival test through
the bounded regularized curves to the two real unitary groups. -/
noncomputable section
namespace ClockFlow.Cutoff
open Real
attribute [local instance] InnerProductSpace.complexToReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {A U F D B V G J : E →L[ℂ] E} {s t δ p q L : ℝ}

def bill (s t p q : ℝ) :=
  2*((2+s)*√(1+p)+(2+t)*√(1+q))+19*prefactor s t

/-- Each input is about one spectral calculus. No mixed bounds on the
energy or the accuracy of the twice-translated vector are inputs. -/
structure Calculus (A U F D : E →L[ℂ] E) (x : E) (s p L : ℝ) where
  curve : Curve (exp (2*L) • A) F s
  inverse : Inverse (exp (2*L) • A) 1 D
  clip : Clip U F D s
  tail : ‖D x‖^2 ≤ exp (-2*L)+p/L

theorem real_steps (x : E) (hx : ‖x‖ = 1) (l : 1 ≤ L)
    (j : E →L[ℝ] E)
    (k : Balance.Kernels (E := E) (A.restrictScalars ℝ) (B.restrictScalars ℝ) j)
    (dom : Balance.Test (E := E) (A.restrictScalars ℝ) (B.restrictScalars ℝ) δ)
    (δ0 : 0 ≤ δ) (e : δ ≤ exp (-16*L))
    (a : Calculus A U F D x s p L) (b : Calculus B V G J x t q L) :
    ‖U (V x)-V (U x)‖ ≤ bill s t p q/√L := by
  have h : gap A B ≤ Balance.price δ (exp (8*L)) := by
    apply ContinuousLinearMap.opNorm_le_bound
    · have y := log_nonneg (by linarith [exp_pos (8*L)] : 1 ≤ 1+exp (8*L))
      unfold Balance.price
      positivity
    exact fun y => Balance.commutator k dom y (exp_pos _)
  have m := reorder a.clip b.clip (logs a.curve) (logs b.curve)
    (damp a.inverse) (damp b.inverse) (abs_nonneg _) h x hx
  rw [abs_of_pos (exp_pos _)] at m
  apply m.trans
  have u := a.clip.pos
  have v := b.clip.pos
  have w : 0 ≤ prefactor s t := by unfold prefactor; positivity
  rw [mul_assoc (prefactor s t)]
  have f := mul_le_mul_of_nonneg_left (heat_bound l e) w
  have g := mul_le_mul_of_nonneg_left (tail_bound l a.tail) (by positivity : 0 ≤ 2+s)
  have i := mul_le_mul_of_nonneg_left (tail_bound l b.tail) (by positivity : 0 ≤ 2+t)
  unfold bill
  simp only [div_eq_mul_inv] at f g i ⊢
  linarith only [f,g,i]

end ClockFlow.Cutoff
