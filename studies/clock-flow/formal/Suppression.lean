import ClockFlow.TailWeight
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Spectral data of x and z = proj(Bx) x, for the spectral measure
of P. Use the two-by-two matrix of real Radon–Nikodym derivatives
against the sum of the two scalar measures. -/
noncomputable section
namespace ClockFlow.Rare
open Real
variable {p q E s t v b r x y z u k m c H Z D : ℝ}

open MeasureTheory
variable {u v w : ℝ}

theorem quadratic (h : 128 ≤ H) (a : 0 ≤ s) (p : 0 ≤ u) (d : 0 ≤ v) (l : w^2 ≤ u*v) :
    2*center H*w ≤ s*u-2*((1-eps s)^2*u)+eps H*u+
      (center H-1/2)*v+exp (2*H)/2*(eps s^2*v) := by
  let i := left s+eps H
  let j := center H+(exp (2*H)*eps s^2-1)/2
  have o : 0 < i := add_pos_of_nonneg_of_pos (left_nonneg a) (eps_pos H)
  have g : center H^2 ≤ i*j := major h a
  have r : 0 ≤ i*u+j*v-2*center H*w := by
    rcases d.eq_or_lt with e|e
    · rw [← e,mul_zero] at l
      have t : w=0 := by nlinarith
      rw [← e,t,mul_zero,mul_zero,add_zero,sub_zero]
      exact mul_nonneg o.le p
    apply nonneg_of_mul_nonneg_right _ (mul_pos o e)
    linarith only [mul_le_mul_of_nonneg_right g (sq_nonneg v),
      mul_le_mul_of_nonneg_right l (sq_nonneg i), sq_nonneg (i*w-center H*v)]
  unfold i j left at r
  linarith only [r]

structure MatrixLaw (p c H t : ℝ) where
  μ : Measure ℝ
  x : ℝ → ℝ
  z : ℝ → ℝ
  w : ℝ → ℝ
  psd : ∀ᵐ s ∂μ, 0 ≤ s ∧ 0 ≤ x s ∧ 0 ≤ z s ∧ w s^2 ≤ x s*z s
  intX : Integrable x μ
  intZ : Integrable z μ
  intW : Integrable w μ
  intP : Integrable (fun s => s*x s) μ
  intT : Integrable (fun s => (1-eps s)^2*x s) μ
  intA : Integrable (fun s => eps s^2*z s) μ
  unit : (∫ s, x s ∂μ) = 1
  size : (∫ s, z s ∂μ) = c
  proj : (∫ s, w s ∂μ) = c
  mean : (∫ s, s*x s ∂μ) = p
  loss : (∫ s, (1-eps s)^2*x s ∂μ) = t
  back : (∫ s, eps s^2*z s ∂μ) = eps H^2*c

theorem suppress (h : 128 ≤ H) (l : MatrixLaw p c H t) :
    center H*c ≤ p-2*t+eps H := by
  have d := integral_mono_ae (μ := l.μ) (l.intW.const_mul (2*center H))
    ((((l.intP.sub (l.intT.const_mul 2)).add (l.intX.const_mul (eps H))).add
      (l.intZ.const_mul (center H-1/2))).add (l.intA.const_mul (exp (2*H)/2)))
    (l.psd.mono (fun _ h' => quadratic h h'.1 h'.2.1 h'.2.2.1 h'.2.2.2))
  erw [integral_add (((l.intP.sub (l.intT.const_mul 2)).add (l.intX.const_mul (eps H))).add
    (l.intZ.const_mul (center H-1/2))) (l.intA.const_mul (exp (2*H)/2)),
    integral_add ((l.intP.sub (l.intT.const_mul 2)).add (l.intX.const_mul (eps H)))
      (l.intZ.const_mul (center H-1/2)),
    integral_add (l.intP.sub (l.intT.const_mul 2)) (l.intX.const_mul (eps H)),
    integral_sub l.intP (l.intT.const_mul 2)] at d
  simp only [integral_const_mul,l.proj,l.mean,l.loss,l.unit,l.size,l.back] at d
  have m : exp (2*H)*eps H^2=1 := by rw [eps,sq,← exp_add,← exp_add,
    show 2*H+(-H+-H)=0 by ring,exp_zero]
  linarith only [d,congrArg (fun r => r*c) m]

end ClockFlow.Rare
