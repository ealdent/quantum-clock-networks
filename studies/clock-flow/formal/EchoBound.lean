import ClockFlow.EchoPrice
import ClockFlow.EchoMatrix
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Reduction from a nonvacuum dilation spectral measure to the sharp
cost and construction of a three-component limiting distribution. -/
noncomputable section
namespace ClockFlow.Return
open Real MeasureTheory Set
variable {s d r e : ℝ}

theorem scaled (hs : 0 < s) (hd : 0 < d) (x : ℝ) :
    bill (s*√d) (s*x) = s*√(d+x^2) := by
  unfold bill
  rw [mul_pow,mul_pow,sq_sqrt hd.le, ← mul_add, sqrt_mul (sq_nonneg _),sqrt_sq hs.le]

def price (d x : ℝ) := 2*√(d+x^2)

theorem best (hs : 0 < s) (hd : 0 < d) :
    ∃ x : ℝ, 0 < x ∧ 1 ≤ 1-cos (s*x) ∧
      ∀ y : ℝ, 1-cos (s*y) ≤ (1-cos (s*x))/price d x * price d y := by
  obtain ⟨z,hz,k,g⟩ := peak (show 0 < s*√d by positivity)
  have pos : 0 < z := lt_of_lt_of_le (by positivity) hz.1
  refine ⟨z/s,by positivity,by rwa [mul_div_cancel₀ _ hs.ne'],fun y => ?_⟩
  have a := g (s*y)
  have t : s*(z/s)=z := mul_div_cancel₀ _ hs.ne'
  have m := scaled hs hd (z/s)
  rw [t] at m
  rw [score,score,scaled hs hd,m, div_le_div_iff₀ (by positivity) (by positivity)] at a
  rw [price,price,t]
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hs
  linarith only [a]

theorem charge {μ : Measure ℝ} (hr : 0 ≤ r)
    (cap : ∀ x, 1-cos (s*x) ≤ r * price d x)
    (fin : Integrable (price d) μ)
    (loss : Integrable (fun x => 1-cos (s*x)) μ)
    (bound : ∫ x, price d x ∂μ ≤ e) :
    ∫ x, (1-cos (s*x)) ∂μ ≤ e*r := by
  apply le_trans (integral_mono loss (fin.const_mul r) cap)
  rw [integral_const_mul,mul_comm e]
  exact mul_le_mul_of_nonneg_left bound hr

theorem optimal (hs : 0 < s) (hd : 0 < d) (he : 0 ≤ e) :
    ∃ x w : ℝ, 0 < x ∧ 0 ≤ w ∧ w ≤ 1 ∧ w*price d x ≤ e ∧
      (∀ y : ℝ, 1-cos (s*y) ≤ (1-cos (s*x))/price d x * price d y) ∧
      (1-w)+w/2*cos (s*x)+w/2*cos (s*(-x)) =
        max 0 (1-e*((1-cos (s*x))/price d x)) ∧
      w/2*sin (s*x)+w/2*sin (s*(-x)) = 0 := by
  obtain ⟨x,hx,f,b⟩ := best hs hd
  obtain ⟨w,p,q,j,l⟩ := lottery he (show 0 < price d x by unfold price; positivity) f rfl
  refine ⟨x,w,hx,p,q,j,b,?_,?_⟩
  · rw [← l,mul_neg,cos_neg]; ring
  · rw [mul_neg,sin_neg]; ring

end ClockFlow.Return
