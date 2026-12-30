import ModularTime.Spectral
import Mathlib.Tactic.LinearCombination

/-! Bounds on both edges of the interpolation strip. The changing phase
of the predictor on the right edge is handled by the estimate for an
arbitrary row. -/
namespace ModularTime.Mixed.Experiment
open Real Finset
open scoped ComplexConjugate
noncomputable section
variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K] (A : Experiment I J K)

def first (q : I × K) : ℂ := (√(A.p q.1) : ℝ) * conj (A.w q.1 q.2)
def rotated (z : ℂ) (k : K) (j : J) := A.v k j * atom (log (A.s j)/2) z
def second (d : I → K → ℝ) (z : ℂ) (q : I × K) : ℂ :=
  (√(A.p q.1) : ℝ) * atom (-log (A.p q.1)/2) z * atom (-d q.1 q.2/2) z *
    row (A.rotated z q.2) (A.u q.1)

theorem factor (d : I → K → ℝ) (z : ℂ) :
    ∑ q, A.coeff q * atom (A.rate d q) z =
      ∑ t, A.first t * A.second d z t := by
  simp only [Fintype.sum_prod_type,coeff,rate,first,second,row,rotated,atom_add,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
  have ss : (↑(√(A.p i)) : ℂ)^2 = ↑(A.p i) := by
    rw [← Complex.ofReal_pow,sq_sqrt (A.positive i).le]
  linear_combination -(conj (A.w i k) * A.v k j * A.u i j *
    atom (-log (A.p i)/2) z * atom (-d i k/2) z * atom (log (A.s j)/2) z) * ss

theorem first_size : size A.first = 1 := by
  simp only [size,Fintype.sum_prod_type,first,norm_mul,mul_pow,Complex.norm_conj,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,sq_sqrt (A.positive _).le,← mul_sum]
  simp_rw [show ∀ i, ∑ k, ‖A.w i k‖^2 = 1 from A.norm_w,mul_one,A.weight]

theorem edge (d : I → K → ℝ) (z : ℂ) :
    ‖∑ q, A.coeff q * atom (A.rate d q) z‖^2 ≤ size (A.second d z) := by
  rw [A.factor]
  simpa only [A.first_size,one_mul] using cauchy A.first (A.second d z)

theorem left (d : I → K → ℝ) (z : ℂ) (hz : z.re = 0) :
    ‖∑ q, A.coeff q * atom (A.rate d q) z‖ ≤ 1 := by
  have unit (i : I) : ∑ k, ‖row (A.rotated z k) (A.u i)‖^2 = 1 := by
    let g j := atom (log (A.s j)/2) z * A.u i j
    have h (k) : row (A.rotated z k) (A.u i) = row (A.v k) g := by
      simp only [row,rotated,g,mul_assoc]
    simp_rw [h]
    change size (fun k => row (A.v k) g) = _
    rw [A.norm_iso]
    simpa only [size,g,norm_mul,atom_norm,hz,mul_zero,exp_zero,one_mul] using A.unit i
  have h := A.edge d z
  have q : size (A.second d z) = 1 := by
    simp only [size,second,Fintype.sum_prod_type,norm_mul,atom_norm,hz,mul_zero,exp_zero,
      mul_one,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,sq_sqrt (A.positive _).le,
      ← mul_sum,unit,A.weight]
  rw [q] at h
  nlinarith only [h]

theorem right (d : I → K → ℝ) {Z : ℝ} (pos : 0 < Z) (bound : A.Estimate d Z)
    (z : ℂ) (hz : z.re = 1) :
    ‖∑ q, A.coeff q * atom (A.rate d q) z‖ ≤ exp (log Z/2) := by
  have sq (u : ℝ) : ‖atom (u/2) z‖^2 = exp u := by
    rw [atom_norm,hz,mul_one,sq,← exp_add]; ring_nf
  have total : ∑ k, size (A.rotated z k) = 1 := by
    simp only [size,rotated,norm_mul,mul_pow,sq,exp_log (A.faithful _)]
    rw [sum_comm]
    simp_rw [← sum_mul,A.col,one_mul,A.trace]
  have atOne (i : I) (k : K) :
      ‖A.second d z (i,k)‖^2 = exp (-d i k)*‖row (A.rotated z k) (A.u i)‖^2 := by
    simp only [second,norm_mul,mul_pow,sq,Complex.norm_real,Real.norm_eq_abs,sq_abs,
      sq_sqrt (A.positive i).le,exp_neg (log _), exp_log (A.positive i),
      mul_inv_cancel₀ (A.positive i).ne',one_mul]
  have q : size (A.second d z) ≤ Z := by
    rw [size,Fintype.sum_prod_type,sum_comm]
    simp_rw [atOne]
    exact (sum_le_sum (s := univ) (fun k _ => bound k (A.rotated z k))).trans
      (by rw [← mul_sum,total,mul_one])
  have p : exp (log Z/2)^2 = Z := by
    rw [pow_two,← exp_add,add_halves,exp_log pos]
  nlinarith only [(A.edge d z).trans q,p,exp_pos (log Z/2)]
end
end ModularTime.Mixed.Experiment
