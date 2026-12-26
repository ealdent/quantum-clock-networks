import ClockFlow.ControlRange
import ClockFlow.GroundSelect
import Mathlib.Analysis.Matrix.Order

/-! Mixed inputs and arbitrary finite measurements.
If two conserving settings give different strict majorities, some
conserving setting has no strict majority. -/
noncomputable section
namespace ClockFlow.Conserving
open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {U V Q : Operator I} {K X : Type*} {D : K → Operator I}

open GroundRelation Finset
open scoped MatrixOrder ComplexOrder
variable {L : Type*} [Fintype L] {M : Operator I} {E : L → Operator I} {i j : L}

def measurement (E : L → Operator I) := (∀ i, (E i).PosSemidef) ∧ ∑ i, E i=1

def read (M : Operator I) (E : L → Operator I) (i : L) (U : Operator I) :=
  avg (onlySide U M) (E i)

omit [DecidableEq I] [Fintype L] in
theorem continuous_read (M : Operator I) (E : L → Operator I) (i : L) :
    Continuous (read M E i) := by
  unfold read avg onlySide
  have c : Continuous fun U : Operator I => E i * (U*M*Uᴴ) :=
    continuous_const.mul ((continuous_id.mul continuous_const).mul continuous_id.star)
  exact Complex.continuous_re.comp c.matrix_trace

theorem total (d : density M) (e : measurement E) (a : allowed D U) :
    (∀ k, 0 ≤ read M E k U) ∧ ∑ k, read M E k U = 1 := by
  have m := side_density (show Uᴴ*U=1 from (unitary.mem_iff.mp a.1).1) d
  constructor
  · intro k
    obtain ⟨B,b⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (e.1 k).nonneg
    rw [read,b]
    exact avg_square m _
  simp only [read,avg,← Complex.re_sum,← Matrix.trace_sum,← Matrix.sum_mul,e.2,
    Matrix.one_mul,m.2,Complex.one_re]

theorem exclusive (d : density M) (e : measurement E) (a : allowed D U)
    (n : i≠j) : read M E i U+read M E j U ≤ 1 := by
  classical
  obtain ⟨p,b⟩ := total d e a
  rw [← b,← sum_pair (f:=fun k => read M E k U) n]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun k _ _ => p k)

theorem ambiguous (d : density M) (e : measurement E) (a : allowed D U) (b : allowed D V)
    (n : i≠j) (p : 1/2 < read M E i U) (q : 1/2 < read M E j V) :
    ∃ W, allowed D W ∧ read M E i W=1/2 ∧ ∀ k, read M E k W ≤ 1/2 := by
  obtain ⟨W,r,h⟩ := response b a (continuous_read M E i)
    (show read M E i V ≤ 1/2 by linarith [exclusive d e b n]) p.le
  refine ⟨_,r,h,fun k => ?_⟩
  by_cases z : i=k
  · rw [← z,h]
  linarith [exclusive d e r z]

end ClockFlow.Conserving
