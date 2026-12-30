import ModularTime.HeatProjection

/-! A normalized test on all frequencies, including the complex
rotations on the right edge of the strip. -/
namespace ModularTime.Heat
open Real Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section
open SignalInfo SignalRead Matrix PathClock Mixed
open scoped MatrixOrder ComplexOrder
namespace Signal
variable {N T : Type} [Fintype N] [DecidableEq N] [Fintype T] (S : Signal T N)

def action (x : Index N → ℂ) := S.U.val * mat x

theorem split (r : T) (z : ℂ) (x : Index N → ℂ) :
    S.load r z x =
      ∑ j : Index N, vec ((S.F r)ᴴ * S.test z (S.action x)) j *
        vec (S.probe r z) j.swap := by
  unfold load B
  simp only [map_row,Fintype.sum_prod_type,vec,fee,atom_add]
  have k (i b) :
      conj (S.F r i b) * (atom (-log (S.p i)/2) z * atom (log (S.s b)/2) z) *
          (S.U.val * mat x * (S.V r).val) i b =
      ∑ j, conj (S.F r i b) * (atom (-log (S.p i)/2) z * S.action x i j) *
        S.probe r z j b := by
    rw [Matrix.mul_apply,Finset.mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [probe,mul_diagonal,action,mul_comm (atom _ _) (atom _ _),
      ← mul_assoc (conj _),omit_zero]
    ring
  simp_rw [k,Prod.swap_prod_mk]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_apply,Finset.sum_mul]
  simp only [conjTranspose_apply,Complex.star_def,test,diagonal_mul]

omit [DecidableEq N] in
theorem size_swap (M : CMat N) :
    Mixed.size (fun j => vec M (Prod.swap j)) = Mixed.size (vec M) := by
  simp only [Mixed.size,Fintype.sum_prod_type,vec,Prod.swap_prod_mk]
  rw [sum_comm]

theorem bound_t (r : T) {z : ℂ} (hz : z.re = 1) (x : Index N → ℂ) :
    ‖S.load r z x‖^2 ≤ Mixed.size (vec ((S.F r)ᴴ * S.test z (S.action x))) := by
  rw [split]
  exact (Mixed.cauchy _ _).trans_eq (by rw [size_swap,norm_probe S r hz,mul_one])

theorem action_size (x : Index N → ℂ) : Mixed.size (vec (S.action x)) = Mixed.size x := by
  apply Complex.ofReal_injective
  rw [← Heat.trace_norm,action,conjTranspose_mul,← Matrix.mul_assoc,
    Matrix.mul_assoc _ S.U.valᴴ,SignalRead.left,Matrix.mul_one,Heat.trace_norm]
  rfl

theorem bound {z : ℂ} (hz : z.re = 1) (x : Index N → ℂ) :
    ∑ r, S.q r * ‖S.load r z x‖^2 ≤ Mixed.size x := by
  apply (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (S.bound_t i hz x) (S.prob i)).trans
  exact (S.contraction _ hz).trans_eq (S.action_size _)

def auxiliary (a : ℝ) (z : ℂ) (x : ℝ) (i : Index N) : ℂ :=
  S.A i * atom (-tax a (S.E i)) (z-1) * PathClock.wave (S.E i*x)

theorem auxiliary_norm (a : ℝ) {z : ℂ} (hz : z.re = 1) (x : ℝ) :
    Mixed.size (S.auxiliary a z x) = 1 := by
  simp only [Mixed.size,auxiliary,norm_mul,PathClock.wave_norm,atom_norm,Complex.sub_re,
    Complex.one_re,hz,sub_self,mul_zero,exp_zero,mul_one]
  exact S.norm

theorem response (a : ℝ) {z : ℂ} (hz : z.re = 1) (x : ℝ) :
    ∑ r, S.q r * ‖S.load r z (S.auxiliary a z x)‖^2 ≤ 1 :=
  (S.bound hz _).trans_eq (S.auxiliary_norm a hz x)

end Signal
end
end ModularTime.Heat
