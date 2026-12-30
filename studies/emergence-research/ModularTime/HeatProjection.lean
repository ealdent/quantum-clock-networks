import ModularTime.HeatRate

/-! The key contraction on the right boundary. Singular spectra are
handled by a zero column and a non-increasing support projection. -/
namespace ModularTime.Heat
open Real Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section
open SignalInfo SignalRead Matrix PathClock Mixed
open scoped MatrixOrder ComplexOrder
namespace Signal
variable {N T : Type} [Fintype N] [DecidableEq N] [Fintype T] (S : Signal T N)

def unit (x : ℝ) (z : ℂ) := if x = 0 then (0:ℂ) else atom (log x/2) z
def test (z : ℂ) (Y : CMat N) :=
  Matrix.diagonal (fun i => atom (-log (S.p i)/2) z) * Y
def probe (r : T) (z : ℂ) := (S.V r).val * Matrix.diagonal (fun i => unit (S.s i) z)

theorem normalize {x : ℝ} (h : 0 ≤ x) {z : ℂ} (hz : z.re = 1) :
    ‖unit x z‖^2 = x := by
  rcases h.eq_or_lt with e|e
  · simp [unit,← e]
  rw [unit,if_neg e.ne',atom_norm,hz,mul_one,sq,← exp_add,add_halves,exp_log e]

theorem shrink {x : ℝ} (h : 0 ≤ x) {z : ℂ} (hz : z.re = 1) :
    x*‖atom (-log x/2) z‖^2 ≤ 1 := by
  rcases h.eq_or_lt with e|e
  · simp [← e]
  rw [atom_norm,hz,mul_one,sq,← exp_add,add_halves,exp_neg,exp_log e,
    mul_inv_cancel₀ e.ne']

theorem norm_probe (r : T) {z : ℂ} (hz : z.re = 1) :
    Mixed.size (vec (S.probe r z)) = 1 := by
  have m (i) : ∑ k, ‖(S.V r).val k i‖^2 = 1 := by
    have u := congrArg (fun M => M i i) (SignalRead.left (S.V r))
    simp only [Matrix.mul_apply,conjTranspose_apply,Complex.star_def,Mixed.cnorm,
      ← Complex.ofReal_sum,one_apply,if_true] at u
    exact_mod_cast u
  simp only [Mixed.size,vec,Fintype.sum_prod_type,probe,mul_diagonal,norm_mul,
    mul_pow,normalize (S.col_prob r _) hz]
  rw [sum_comm]
  simp only [← sum_mul,m,one_mul,S.col_total r]

theorem omit_zero (r : T) (a b : N) (z : ℂ) :
    conj (S.F r a b) * atom (log (S.s b)/2) z =
      conj (S.F r a b) * unit (S.s b) z := by
  unfold unit
  split_ifs with h
  · have m := (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖S.F r i b‖)).mp
      ((S.cols r b).trans h) a (mem_univ _)
    simp [show S.F r a b = 0 by simpa using m]
  rfl

theorem frame_identity (Y : CMat N) :
    ∑ r, S.q r * Mixed.size (vec ((S.F r)ᴴ * Y)) =
      ∑ i, ∑ k, S.p i * ‖Y i k‖^2 := by
  apply Complex.ofReal_injective
  have h : (((Yᴴ * mix S.q S.F) * Y).trace) =
      ((Yᴴ * D S.p) * Y).trace := congrArg (fun M => (Yᴴ * M * Y).trace) S.mean
  refine Eq.trans ?_ (h.trans ?_)
  · simp only [mix,Finset.mul_sum,Finset.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul,Complex.ofReal_sum,Complex.ofReal_mul]
    refine sum_congr rfl fun r _ => ?_
    rw [← Heat.trace_norm,conjTranspose_mul,conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  rw [Matrix.mul_assoc,dot_trace]
  simp only [D,vec,Fintype.sum_prod_type,diagonal_mul,Complex.ofReal_sum,Complex.ofReal_mul,
    mul_left_comm (conj _),Mixed.cnorm]

theorem contraction (Y : CMat N) {z : ℂ} (hz : z.re = 1) :
    ∑ r, S.q r * Mixed.size (vec ((S.F r)ᴴ * S.test z Y)) ≤ Mixed.size (vec Y) := by
  rw [frame_identity]
  simp only [Mixed.size,vec,Fintype.sum_prod_type,test,diagonal_mul,norm_mul,mul_pow,← mul_assoc]
  exact sum_le_sum fun i _ => sum_le_sum fun _ _ =>
    mul_le_of_le_one_left (sq_nonneg _) (shrink (S.row_prob i) hz)

end Signal
end
end ModularTime.Heat
