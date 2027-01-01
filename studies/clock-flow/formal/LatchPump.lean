import ClockFlow.Latch
import Mathlib.Data.Real.Sqrt

/-! Two norms give the exact deficit for a wandering subspace.
Work on the underlying real Hilbert space after aligning one phase. -/
noncomputable section
namespace ClockFlow.Latch
open Real
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {x y u v : H} {p q r f : ℝ}

/-- x,y are the future and remaining components of a unit state.
u,v are those of its one-step translate. -/
structure Cut (x y u v : H) (p f : ℝ) : Prop where
  norm : ‖x‖^2+‖y‖^2 = 1
  step : ‖u‖^2+‖v‖^2 = 1
  gain : ‖u‖^2 = ‖x‖^2+p
  align : inner ℝ x u + inner ℝ v y = f

def waste (x y u v : H) (r : ℝ) := ‖x-r • u‖^2 + ‖v-r • y‖^2

theorem squares (c : Cut x y u v p f) (r : ℝ) :
    waste x y u v r = 1-p + r^2*(1+p) - 2*r*f := by
  have g := c.gain
  have t : ‖u‖^2+‖y‖^2 = 1+p := by linarith [c.norm]
  have h : ‖x‖^2+‖v‖^2 = 1-p := by linarith [c.step]
  rw [waste,norm_sub_sq_real,norm_sub_sq_real,real_inner_smul_right,real_inner_smul_right,
    norm_smul,norm_smul,mul_pow,mul_pow,Real.norm_eq_abs,sq_abs,← c.align]
  linarith only [h,congrArg (fun a => r^2*a) t]

theorem nonneg (x y u v : H) (r : ℝ) : 0 ≤ waste x y u v r :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem disk (c : Cut x y u v p f) (h : 0 ≤ q) (t : q ≤ p) : q^2+f^2 ≤ 1 := by
  have d : 0 < 1+p := by linarith
  have a := nonneg x y u v (f/(1+p))
  rw [squares c] at a
  field_simp at a
  nlinarith

def ratio (q : ℝ) := √(1-q^2)/(1+q)

theorem ratio_sq (h : 0 ≤ q) (k : q ≤ 1) :
    ratio q ^ 2 = (1-q)/(1+q) := by
  rw [ratio,div_pow,sq_sqrt (by nlinarith)]
  field_simp
  ring

theorem below (h : 0 < q) (k : q ≤ 1) : 0 ≤ ratio q ∧ ratio q < 1 := by
  have a : ratio q ^ 2 < 1 := by rw [ratio_sq h.le k,div_lt_one (by positivity)]; linarith
  exact ⟨by unfold ratio; positivity,by nlinarith⟩

theorem deficit (c : Cut x y u v p f) (h : 0 < q) (k : q ≤ 1) :
    waste x y u v (ratio q)+(1-ratio q^2)*(p-q) = 2*ratio q*(√(1-q^2)-f) := by
  rw [squares c,ratio_sq h.le k,ratio]
  field_simp
  nlinarith only [sq_sqrt (show 0 ≤ 1-q^2 by nlinarith)]

theorem rigid (c : Cut x y u v p f) (h : 0 < q) (k : q ≤ 1)
    (t : q ≤ p) (eq : f = √(1-q^2)) :
    p=q ∧ x=ratio q • u ∧ v=ratio q • y := by
  have a := deficit c h k
  rw [eq,sub_self,mul_zero] at a
  obtain ⟨g,l⟩ := below h k
  have b : 0 < 1-ratio q^2 := by nlinarith
  have z := nonneg x y u v (ratio q)
  have w : p = q := by nlinarith
  rw [w,sub_self,mul_zero,add_zero,waste] at a
  exact ⟨w,sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [sq_nonneg ‖v-ratio q • y‖])),
    sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [sq_nonneg ‖x-ratio q • u‖]))⟩

end ClockFlow.Latch
