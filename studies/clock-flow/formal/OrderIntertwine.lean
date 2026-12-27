import ClockFlow.AnswerContrasts
import ClockFlow.OrbitSquareRoot

/-! Extending an exact transfer that respects an arbitrary family of
charges. The two maps may have nontrivial kernels. -/
noncomputable section
namespace ClockFlow.Order
open Matrix Finset Conserving Tag
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L J D : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype L] [DecidableEq L] {P F A B X Y H U : Operator I} {G : Operator J}
  {M N : Matrix J I ℂ} {K T : L → Operator I}

omit [DecidableEq I] [DecidableEq J] in
theorem reverse (a : H.IsHermitian) (g : G.IsHermitian) (m : G*M=M*H) :
    Mᴴ*G=H*Mᴴ := by
  have q := congrArg Matrix.conjTranspose m
  rwa [conjTranspose_mul,conjTranspose_mul,g.eq,a.eq] at q

omit [DecidableEq I] [DecidableEq J] in
theorem gram_central (a : H.IsHermitian) (g : G.IsHermitian) (m : G*M=M*H) :
    Commute (Mᴴ*M) H := by
  rw [Commute,SemiconjBy,Matrix.mul_assoc,← m,← Matrix.mul_assoc,reverse a g m,
    Matrix.mul_assoc]

omit [DecidableEq J] in
theorem fit_central (a : H.IsHermitian) (g : G.IsHermitian)
    (m : G*M=M*H) (n : G*N=N*H) : Commute (fit M N) G := by
  have q := one_test.mp
    (reciprocal_here (gram_herm M) (one_test.mpr (gram_central a g m)))
  rw [Commute,SemiconjBy,fit,Matrix.mul_assoc,reverse a g m,← Matrix.mul_assoc,
    Matrix.mul_assoc N _ H,q.eq,← Matrix.mul_assoc,← n,Matrix.mul_assoc,Matrix.mul_assoc,
    Matrix.mul_assoc]

theorem extend {C : D → Operator J} {E : D → Operator I}
    (g : ∀ i, (C i).IsHermitian) (h : ∀ i, (E i).IsHermitian)
    (m : ∀ i, C i*M=M*E i) (n : ∀ i, C i*N=N*E i) (r : Mᴴ*M=Nᴴ*N) :
    ∃ V, V ∈ unitary (Operator J) ∧ (∀ i, Commute V (C i)) ∧ V*M=N := by
  have s : selfClosed (Set.range C) := by
    rintro _ ⟨i,rfl⟩
    exact ⟨i,(g i).eq.symm⟩
  have z : fit M N ∈ central (Set.range C) := by
    rintro _ ⟨i,rfl⟩
    exact fit_central (h i) (g i) (m i) (n i)
  obtain ⟨V,v,b,t⟩ := extend_on s z (fit_partial r) (fit_sends r)
    (by rw [fit_adjoint r]; exact fit_sends r.symm)
  exact ⟨V,v,fun i => b _ ⟨i,rfl⟩,t⟩

end ClockFlow.Order
