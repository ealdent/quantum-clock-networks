import Frontiers.path_capacity.extensions.SingleDate

/-! A binary test difference contracts the real Hilbert space of purification amplitudes. -/
namespace DateBit
open RemoteTime PathClock PathMoments Matrix Finset SignalInfo MeasureTheory Real
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ}

open scoped RealInnerProductSpace
variable {F G : CMat (Fin d)}

theorem inner_value (A X : CMat (Fin d)) :
    ⟪ket X, ket (A*X)⟫ = value A (X*Xᴴ) := by
  rw [lift_trace,value,← Matrix.mul_assoc A,trace_mul_cycle,Matrix.mul_assoc]

theorem shorten (f : F.PosSemidef) (g : G.PosSemidef) (e : F+G=1) (X : CMat (Fin d)) :
    ‖ket ((F-G)*X)‖ ≤ ‖ket X‖ := by
  let A := F-G
  have a : A.IsHermitian := f.1.sub g.1
  have h : 0 ≤ value (1-A*A) (X*Xᴴ) :=
    product (posSemidef_mul_conjTranspose_self' X) (contract f g e)
  have q : value (A*A) (X*Xᴴ) ≤ value 1 (X*Xᴴ) := by
    rwa [value,sub_mul,trace_sub,Complex.sub_re,sub_nonneg] at h
  rw [← inner_value,← inner_value,Matrix.one_mul,real_inner_self_eq_norm_sq,
    lift_trace,Matrix.mul_assoc A,← Matrix.mul_assoc] at q
  apply le_of_sq_le_sq _ (norm_nonneg _)
  change ‖ket (A*X)‖^2 ≤ _
  rw [← real_inner_self_eq_norm_sq,lift_trace,conjTranspose_mul,a.eq]
  exact q

end
end DateBit
