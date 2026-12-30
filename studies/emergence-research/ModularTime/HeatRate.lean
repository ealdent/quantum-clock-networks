import ModularTime.HeatSignal

/-! Three-lines derivative for an unrestricted mixed orbit. -/
namespace ModularTime.Heat
open Real Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section
open SignalInfo SignalRead Matrix PathClock Mixed
open scoped MatrixOrder ComplexOrder
namespace Signal
variable {N T : Type} [Fintype N] [DecidableEq N] [Fintype T] (S : Signal T N)

def coeff (r : T) (j i : Index N) : ℂ :=
  conj (vec (S.F r) j) * (S.B r j i * S.W r i)
def fee (j : Index N) := -log (S.p j.1)/2 + log (S.s j.2)/2
def rate (a : ℝ) (j i : Index N) := S.fee j + -tax a (S.E i)
def load (r : T) (z : ℂ) (x : Index N → ℂ) :=
  ∑ j, conj (vec (S.F r) j) * atom (S.fee j) z * Mixed.row (S.B r j) x
def damp (a : ℝ) (r : T) (z : ℂ) (i : Index N) :=
  S.W r i * atom (-tax a (S.E i)) z
def integralCoeff (p : T × Index N × Index N) :=
  (S.q p.1:ℂ) * S.coeff p.1 p.2.1 p.2.2
def integralRate (a : ℝ) (p : T × Index N × Index N) := S.rate a p.2.1 p.2.2

theorem triple {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (f : A × B × C → ℂ) :
    ∑ p, f p = ∑ i, ∑ j, ∑ k, f (i,j,k) := by
  simp only [Fintype.sum_prod_type]

theorem expand (a : ℝ) (z : ℂ) :
    ∑ p, S.integralCoeff p * atom (S.integralRate a p) z =
      ∑ r, (S.q r:ℂ) * S.load r z (S.damp a r z) := by
  rw [triple]
  simp only [integralCoeff,integralRate,coeff,rate,load,damp,
    Mixed.row,atom_add,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem partial_sum (r : T) (j) : ∑ i, S.coeff r j i = (↑(‖vec (S.F r) j‖^2):ℂ) := by
  simp only [coeff,← mul_sum]
  change conj (vec (S.F r) j) * Mixed.row (S.B r j) (S.W r) = _
  rw [← S.entry,Mixed.cnorm]

theorem identity : ∑ p, S.integralCoeff p = 1 := by
  rw [triple]
  simp only [integralCoeff,← mul_sum,partial_sum,← Complex.ofReal_sum]
  change ∑ r, (S.q r:ℂ)*(Mixed.size (vec (S.F r)):ℂ) = _
  simp only [F_norm,Complex.ofReal_one,mul_one,← Complex.ofReal_sum,S.total]

theorem paid (r : T) (a : ℝ) :
    ∑ j, ∑ i, S.coeff r j i * (↑(tax a (S.E i)):ℂ) = (S.charge a:ℂ) := by
  let x i := S.W r i * (↑(tax a (S.E i)):ℂ)
  trans ∑ j, conj (Mixed.row (S.B r j) (S.W r)) * Mixed.row (S.B r j) x
  · simp only [coeff,entry,x,Mixed.row,mul_sum,mul_assoc]
  · rw [B,unitary_change]
    simp only [charge,Complex.ofReal_sum,x,← mul_assoc,Mixed.cnorm,W_norm,Complex.ofReal_mul]

theorem weighted (r : T) (a : ℝ) :
    ∑ j, ∑ i, S.coeff r j i * (S.rate a j i:ℂ) =
      (↑((∑ j, ‖vec (S.F r) j‖^2 * S.fee j)-S.charge a):ℂ) := by
  simp only [rate,Complex.ofReal_add,Complex.ofReal_neg,mul_add,mul_neg,sum_add_distrib,
    sum_neg_distrib,← sum_mul,partial_sum,paid,Complex.ofReal_sum,
    Complex.ofReal_mul,sub_eq_add_neg]

theorem gains (r : T) :
    ∑ j, ‖vec (S.F r) j‖^2 * S.fee j =
       (∑ i, (∑ b, ‖S.F r i b‖^2) * (-log (S.p i)/2)) - Mixed.entropy S.s/2 := by
  simp only [Fintype.sum_prod_type,fee,vec,mul_add,sum_add_distrib,← sum_mul]
  rw [sum_comm (f := fun i b => ‖S.F r i b‖^2 * (log (S.s b)/2))]
  simp only [← sum_mul,cols,Mixed.entropy,mul_div_assoc',← sum_div]
  ring

theorem derivative (a : ℝ) :
    (∑ p, S.integralCoeff p * (↑(S.integralRate a p):ℂ)).re =
      (Mixed.entropy S.p-Mixed.entropy S.s)/2 - S.charge a := by
  rw [triple]
  simp only [integralCoeff,integralRate,mul_assoc,← mul_sum,
    weighted,← Complex.ofReal_mul,← Complex.ofReal_sum,Complex.ofReal_re,gains,mul_sub,
    sum_sub_distrib,← sum_mul,S.total,one_mul]
  simp only [mul_sum,← mul_assoc]
  rw [sum_comm]
  have m (i) : ∑ r, ∑ b, S.q r * ‖S.F r i b‖^2 = S.p i := by
    simp only [← mul_sum,rows]
  simp only [← sum_mul,m,Mixed.entropy,mul_div_assoc',mul_neg,← sum_div,sum_neg_distrib]
  ring

theorem left_t (a : ℝ) (r : T) (z : ℂ) (hz : z.re = 0) :
    ‖S.load r z (S.damp a r z)‖ ≤ 1 := by
  let x j := conj (vec (S.F r) j) * atom (S.fee j) z
  let y j := Mixed.row (S.B r j) (S.damp a r z)
  have h := Mixed.cauchy x y
  have u : Mixed.size x = 1 := by
    simp only [x,Mixed.size,norm_mul,Complex.norm_conj,atom_norm,hz,mul_zero,exp_zero,mul_one]
    exact S.F_norm r
  have v : Mixed.size y = 1 := by
    unfold y B
    rw [unitary_size]
    simp only [Mixed.size,damp,norm_mul,atom_norm,hz,mul_zero,exp_zero,mul_one,W_norm]
    exact S.norm
  rw [u,v,one_mul,← one_pow 2] at h
  exact le_of_sq_le_sq h zero_le_one

theorem left (a : ℝ) (z : ℂ) (hz : z.re = 0) :
    ‖∑ p, S.integralCoeff p * atom (S.integralRate a p) z‖ ≤ 1 := by
  rw [S.expand]
  apply (norm_sum_le _ _).trans
  refine le_trans (sum_le_sum ?_) S.total.le
  intro r _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (S.prob r)]
  exact mul_le_of_le_one_right (S.prob r) (S.left_t a r z hz)

end Signal
end
end ModularTime.Heat
