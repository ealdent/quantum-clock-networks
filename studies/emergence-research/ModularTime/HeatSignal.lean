import ModularTime.HeatBound
import ModularTime.Horizontal

/-! The amplitude orbit in the physical energy basis and in an
eigenbasis of each of its two marginals. The two bases need not agree. -/
namespace ModularTime.Heat
open Real Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section
open SignalInfo SignalRead Matrix PathClock
open scoped MatrixOrder ComplexOrder
variable {N T : Type} [Fintype N] [DecidableEq N] [Fintype T]

abbrev Index (N : Type) := N × N
def vec (M : CMat N) (j : Index N) := M j.1 j.2
def mat (f : Index N → ℂ) : CMat N := Matrix.of fun i j => f (i,j)
def twist (A : Index N → ℂ) (E : Index N → ℝ) (t : ℝ) (i : Index N) :=
  A i * wave (E i*t)

def mix (q : T → ℝ) (F : T → CMat N) := ∑ t, (q t:ℂ) • (F t * (F t)ᴴ)
def convert (U V : Frame N) (j i : Index N) := U.val j.1 i.1 * V.val i.2 j.2

theorem map_row (U V : Frame N) (x : Index N → ℂ) (j : Index N) :
    Mixed.row (convert U V j) x = (U.val * mat x * V.val) j.1 j.2 := by
  simp only [Mixed.row,convert,Fintype.sum_prod_type,Matrix.mul_apply,mat,Matrix.of_apply,
    Finset.sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [DecidableEq N] in
theorem dot_trace (X Y : CMat N) :
    (Xᴴ * Y).trace = ∑ i, conj (vec X i) * vec Y i := by
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply,conjTranspose_apply,Complex.star_def,
    vec,Fintype.sum_prod_type]
  rw [sum_comm]

omit [DecidableEq N] in
theorem trace_norm (X : CMat N) : (Xᴴ * X).trace = (Mixed.size (vec X):ℂ) :=
  (dot_trace X X).trans (Mixed.rowsum _)

theorem unitary_change (U V : Frame N) (x y : Index N → ℂ) :
    ∑ j, conj (Mixed.row (convert U V j) x) * Mixed.row (convert U V j) y =
      ∑ i, conj (x i) * y i := by
  have e : ( (U.val * mat x * V.val)ᴴ * (U.val * mat y * V.val)).trace =
      ((mat x)ᴴ * mat y).trace := by
    rw [conjTranspose_mul,conjTranspose_mul,Matrix.mul_assoc _ (mat y),
      ← Matrix.mul_assoc,Matrix.mul_assoc _ _ U.val,Matrix.mul_assoc _ U.valᴴ,left,
      Matrix.mul_one,trace_mul_cycle,Matrix.mul_assoc _ V.val V.valᴴ,right,Matrix.mul_one,trace_mul_comm]
  rw [dot_trace,dot_trace] at e
  simp only [map_row]
  exact e

theorem unitary_size (U V : Frame N) (x : Index N → ℂ) :
    Mixed.size (fun j => Mixed.row (convert U V j) x) = Mixed.size x := by
  have a := unitary_change U V x x
  rw [Mixed.rowsum (fun j => Mixed.row (convert U V j) x),Mixed.rowsum] at a
  exact Complex.ofReal_injective a

def inFrame (U V : Frame N) (A : Index N → ℂ) :=
  U.val * mat A * V.val

structure Signal (T N : Type) [Fintype T] [Fintype N] [DecidableEq N] where
  q : T → ℝ
  t : T → ℝ
  A : Index N → ℂ
  E : Index N → ℝ
  U : Frame N
  V : T → Frame N
  p : N → ℝ
  s : N → ℝ
  prob : ∀ j, 0 ≤ q j
  total : ∑ j, q j = 1
  times : ∀ j, t j ∈ Set.Icc (0:ℝ) 1
  norm : Mixed.size A = 1
  mean : mix q (fun j => inFrame U (V j) (twist A E (t j))) = D p
  inside : ∀ j, let M := inFrame U (V j) (twist A E (t j)); Mᴴ * M = D s

namespace Signal
variable (S : Signal T N)

def W (r : T) := twist S.A S.E (S.t r)
def F (r : T) := inFrame S.U (S.V r) (S.W r)
def B (r : T) := convert S.U (S.V r)
def charge (a : ℝ) := ∑ i, ‖S.A i‖^2 * tax a (S.E i)

theorem entry (r : T) (j : Index N) :
    vec (S.F r) j = Mixed.row (S.B r j) (S.W r) := (map_row _ _ _ _).symm
theorem W_norm (r i) : ‖S.W r i‖ = ‖S.A i‖ := by simp [W,twist,wave_norm]
theorem F_norm (r) : Mixed.size (vec (S.F r)) = 1 := by
  simp only [show vec (S.F r) = fun j => Mixed.row (convert S.U (S.V r) j) (S.W r) from
    funext (S.entry r),unitary_size]
  simpa only [Mixed.size,W_norm] using (show Mixed.size (S.W r) = Mixed.size S.A by
    simp only [Mixed.size,W_norm]).trans S.norm

theorem cols (r b) : ∑ i, ‖S.F r i b‖^2 = S.s b := by
  have e : ((S.F r)ᴴ * S.F r) b b = D S.s b b := congrArg (fun M => M b b) (S.inside r)
  rw [D,diagonal_apply_eq,Matrix.mul_apply] at e
  simp only [conjTranspose_apply,Complex.star_def,Mixed.cnorm,← Complex.ofReal_sum] at e
  exact Complex.ofReal_injective e

theorem rows (i) : ∑ r, S.q r * ∑ b, ‖S.F r i b‖^2 = S.p i := by
  have e : mix S.q S.F i i = D S.p i i := congrArg (fun M => M i i) S.mean
  rw [D,diagonal_apply_eq] at e
  simp only [mix,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,
    conjTranspose_apply,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_sum,← Complex.ofReal_mul] at e
  exact Complex.ofReal_injective e

theorem col_prob (r : T) (b) : 0 ≤ S.s b :=
  (S.cols r b) ▸ sum_nonneg fun _ _ => sq_nonneg _

theorem row_prob (i) : 0 ≤ S.p i :=
  (S.rows i) ▸ sum_nonneg fun _ _ =>
    mul_nonneg (S.prob _) (sum_nonneg fun _ _ => sq_nonneg _)

theorem col_total (r : T) : ∑ b, S.s b = 1 := by
  simp_rw [← S.cols r]
  rw [sum_comm]
  simpa only [Mixed.size,vec,Fintype.sum_prod_type] using S.F_norm r

end Signal
end
end ModularTime.Heat
