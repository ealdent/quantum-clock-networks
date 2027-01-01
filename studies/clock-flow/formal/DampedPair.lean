import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Realification of two positive contractions A,B and the complex
structure J. The generator JAB conserves the B form. -/
noncomputable section
namespace ClockFlow.Balance
open Real
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A B J L K : E →L[ℝ] E} {x : E} {t δ : ℝ}

structure Positive (A : E →L[ℝ] E) : Prop where
  symm : ∀ x y, inner ℝ x (A y) = inner ℝ (A x) y
  eff : ∀ x, ‖A x‖^2 ≤ inner ℝ x (A x)

theorem Positive.shrink (p : Positive A) (x : E) : ‖A x‖ ≤ ‖x‖ := by
  have k := (p.eff x).trans (real_inner_le_norm _ _)
  by_contra! h
  nlinarith [norm_nonneg x]

theorem Positive.le (p : Positive A) (x : E) : inner ℝ x (A x) ≤ ‖x‖^2 :=
  (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (p.shrink x)
    (norm_nonneg x)).trans_eq (sq _).symm)

structure Kernels (A B J : E →L[ℝ] E) : Prop where
  left : Positive A
  right : Positive B
  norm : ∀ x, ‖J x‖ = ‖x‖
  skew : ∀ x y, inner ℝ x (J y) = -inner ℝ (J x) y
  a : ∀ x, A (J x)=J (A x)
  b : ∀ x, B (J x)=J (B x)

def turn (A B J : E →L[ℝ] E) := J.comp (A.comp B)

structure Energy (B L K : E →L[ℝ] E) : Prop where
  weight : Positive B
  controls : ∀ x, ‖L x‖^2 ≤ inner ℝ x (B x)
  adj : ∀ x y, inner ℝ x (L y) = inner ℝ (K x) y
  balance : ∀ x, inner ℝ (B x) (L x) = 0

theorem Kernels.generator (d : Kernels A B J) : Energy B (turn A B J) (-turn B A J) := by
  refine ⟨d.right,?_,?_,?_⟩
  · intro x
    change ‖J (A (B x))‖^2 ≤ _
    rw [d.norm]
    exact (pow_le_pow_left₀ (norm_nonneg _) (d.left.shrink (B x)) 2).trans (d.right.eff _)
  · intro x y
    change inner ℝ x (J (A (B y))) = inner ℝ (-J (B (A x))) y
    rw [d.skew,d.left.symm,d.a,d.right.symm,d.b,inner_neg_left]
  intro x
  change inner ℝ (B x) (J (A (B x))) = 0
  have g := d.skew (B x) (A (B x))
  rw [d.left.symm,d.a,real_inner_comm (B x)] at g
  linarith

end ClockFlow.Balance
