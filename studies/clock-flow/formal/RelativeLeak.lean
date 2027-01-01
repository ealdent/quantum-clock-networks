import ClockFlow.RelativeKraus

/-! One mixed input detects every column that could leave the
sector, even if one ignores which outcome was obtained. -/
noncomputable section
namespace ClockFlow.RelativeCode
open Matrix Finset Meter Flux GroundRelation
open scoped ComplexOrder ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {T : Matrix J I ℂ} {A B : Obs I} {P Q : Obs J}

def loss (T : Matrix J I ℂ) (P : Obs J) :=
  avg (P * side T * Pᴴ) (outside T)

theorem loss_identity (h : Tᴴ*T=1) (P : Obs J) :
    trace (outside T * (P * side T * Pᴴ)) =
    trace ((outside T * (P*T))ᴴ * (outside T * (P*T))) := by
  have e : P * side T * Pᴴ = (P*T) * (P*T)ᴴ := by
    simp only [side,conjTranspose_mul,Matrix.mul_assoc]
  have v : outside T * outside T = outside T := (complement (side_ok h)).2
  rw [e,conjTranspose_mul (outside T),outside_adj,Matrix.mul_assoc (P*T)ᴴ,
    ← Matrix.mul_assoc (outside T) (outside T),v,trace_mul_comm (P*T)ᴴ,Matrix.mul_assoc (outside T)]

theorem loss_positive (h : Tᴴ*T=1) (P : Obs J) : 0 ≤ loss T P := by
  rw [loss,avg,loss_identity h]
  exact (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self _).trace_nonneg).1

theorem loss_zero (h : Tᴴ*T=1) (P : Obs J) : loss T P = 0 ↔ respects T P := by
  have e : outside T * (P*T) = P*T - T*pull T P := by
    simp only [outside,side,Matrix.sub_mul,Matrix.one_mul,pull,Matrix.mul_assoc]
  rw [loss,avg,loss_identity h,respects,← sub_eq_zero (a:=P*T),← e]
  generalize outside T * (P*T) = D
  constructor
  · intro k
    exact sq_zero _ (Complex.ext k
      (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self D).trace_nonneg).2.symm)
  intro k
  rw [k,Matrix.mul_zero,trace_zero,Complex.zero_re]

variable {L : Type*} [Fintype L]

theorem one_test (h : Tᴴ*T=1) (V : L → Obs J) :
    avg (∑ l, V l * side T * (V l)ᴴ) (outside T) = 0 ↔ ∀ l, respects T (V l) := by
  rw [avg,Matrix.mul_sum,trace_sum,Complex.re_sum]
  change ∑ l, loss T (V l) = 0 ↔ _
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun l _ => loss_positive h (V l))]
  simp only [mem_univ,true_implies,loss_zero h]

end ClockFlow.RelativeCode
