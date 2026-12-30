import ModularTime.Boundary

/-! A conditional entropy bound with the best quadratic predictor.
Taking the real derivative of the finite spectral sum is exact. -/
namespace ModularTime.Mixed.Experiment
open Real Finset
open scoped ComplexConjugate
noncomputable section
variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K] (A : Experiment I J K)

theorem decompose (i : I) (b : K → ℝ) (f : J → ℝ) :
    ∑ k, ∑ j, A.coeff (i,k,j) * (↑(b k + f j) : ℂ) =
      (↑(A.p i * (∑ k, ‖A.w i k‖^2 * b k) +
        A.p i * (∑ j, ‖A.u i j‖^2 * f j)) : ℂ) := by
  simp only [Complex.ofReal_add,mul_add,sum_add_distrib]
  congr 1
  · rw [Complex.ofReal_mul,Complex.ofReal_sum,mul_sum]
    refine sum_congr rfl fun k _ => ?_
    simp only [coeff,← sum_mul,← mul_sum]
    change A.p i * (conj (A.w i k) * A.w i k) * (b k:ℂ) = _
    rw [cnorm,Complex.ofReal_mul,mul_assoc]
  · let g (j : J) := A.u i j * (f j:ℂ)
    trans (A.p i : ℂ) * ∑ k, conj (A.w i k) * row (A.v k) g
    · simp only [coeff,row,g,mul_sum]
      refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
      ring
    · change (A.p i : ℂ) * (∑ k, conj (row (A.v k) (A.u i)) * row (A.v k) g) = _
      rw [A.change,Complex.ofReal_mul,Complex.ofReal_sum]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      rw [show g j = _ from rfl,← mul_assoc,cnorm,Complex.ofReal_mul]

theorem derivative (d : I → K → ℝ) :
    (∑ q, A.coeff q * (A.rate d q:ℂ)).re =
      (entropy A.p - entropy A.s - A.cost d)/2 := by
  have value (i : I) :
      ∑ k, ∑ j, A.coeff (i,k,j) * (A.rate d (i,k,j):ℂ) =
      (↑(A.p i * (-log (A.p i)/2 -
         (∑ k, ‖A.w i k‖^2 * d i k)/2) +
         A.p i * (∑ j, ‖A.u i j‖^2 * (log (A.s j)/2))) : ℂ) := by
    apply (A.decompose i (fun k => -log (A.p i)/2 + -d i k/2)
      (fun j => log (A.s j)/2)).trans
    have h : ∑ k, ‖A.w i k‖^2 = 1 := A.norm_w i
    simp only [mul_add,sum_add_distrib,← sum_mul,h,one_mul,mul_div_assoc',mul_neg,
      ← sum_div,sum_neg_distrib]
    ring
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type,value]
  rw [← Complex.ofReal_sum,Complex.ofReal_re,sum_add_distrib]
  have v : ∑ i, A.p i * (∑ j, ‖A.u i j‖^2*(log (A.s j)/2)) =
      (∑ j, A.s j * log (A.s j))/2 := by
    simp_rw [mul_sum,← mul_assoc]
    rw [sum_comm]
    simp_rw [← sum_mul,A.diagonal,mul_div_assoc',← sum_div]
  rw [v]
  unfold entropy cost
  simp only [mul_sub, mul_div_assoc',mul_neg,sum_sub_distrib,← sum_div,sum_neg_distrib]
  ring

/-- Entropic interpolation theorem, with noncommuting side information.
The cost array can be any real function of a label and a predictor outcome. -/
theorem predict (d : I → K → ℝ) {Z : ℝ} (pos : 0 < Z) (bound : A.Estimate d Z) :
    entropy A.p - entropy A.s ≤ A.cost d + log Z := by
  have g := exponential A.coeff (A.rate d) (log Z/2) A.total (A.left d)
    (A.right d pos bound)
  rw [A.derivative] at g
  linarith

end
end ModularTime.Mixed.Experiment
