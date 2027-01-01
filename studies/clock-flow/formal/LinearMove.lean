import ClockFlow.LinearOptions

/-! A reversible change of a fixed state, or a nonzero
amplitude between specified subspaces, is exactly a linear test. -/
noncomputable section
namespace ClockFlow.Conserving
open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {U V A B X Y Q : Operator I} {K L : Type*} {D : K → Operator I} {H : L → Operator I}

theorem fixed (u : U ∈ unitary (Operator I)) : channel U Q=Q ↔ Commute U Q := by
  rw [channel]
  constructor
  · intro h
    have k := congrArg (fun X => X*U) h
    dsimp only at k
    rw [Matrix.mul_assoc _ Uᴴ,before u,Matrix.mul_one] at k
    exact k
  intro k
  rw [k.eq,Matrix.mul_assoc,after u,Matrix.mul_one]

def moves (D : K → Operator I) (H : L → Operator I) (Q : Operator I) :=
  ∃ U, allowed H U ∧ selectable D (channel U) ∧ channel U Q≠Q

theorem move_test [Nonempty I] :
    moves D H Q ↔ ∃ X, X ∈ options D H ∧ ¬Commute X Q := by
  simp only [← one_test]
  rw [← possible]
  exact exists_congr fun _ => and_congr_right fun u => by rw [ne_eq,fixed u.1,one_test]

theorem supplied (k : K) (c : D k ∈ symmetries H) : D k ∈ options D H := by
  rintro X (h|h)
  · exact (central_iff.mp h _ ⟨k,Or.inl rfl⟩).symm
  exact central_iff.mp c _ h

theorem unchanged [Nonempty I] (q : Q.IsHermitian) (a : ∀ k, Commute (D k) Q) :
    ¬moves D H Q := by
  have m : Q ∈ symmetries D := by
    rintro _ ⟨k,rfl|rfl⟩
    · exact (a k).symm
    exact (adjoint_test (X:=D k) (Y:=Q) (by rw [q.eq]; exact a k)).symm
  rw [move_test]
  exact fun ⟨_,x,n⟩ => n (central_iff.mp x _ (Or.inl m))

theorem no_conflict [Nonempty I] (q : Q.IsHermitian) (a : ∀ k, D k ∈ symmetries H) :
    moves D H Q ↔ ∃ k, ¬Commute (D k) Q := by
  constructor
  · intro h
    by_contra! b
    exact unchanged q b h
  rintro ⟨k,b⟩
  exact move_test.mpr ⟨_,supplied k (a k),b⟩

def noTransfer (A B : Operator I) : Submodule ℂ (Operator I) where
  carrier := {X | B*X*A=0}
  zero_mem' := by simp
  add_mem' := by
    intro X Y x y
    change B*(X+Y)*A=0
    rw [Matrix.mul_add,Matrix.add_mul,show B*X*A=0 from x,show B*Y*A=0 from y,add_zero]
  smul_mem' := by
    intro c X x
    change B*(c • X)*A=0
    rw [Matrix.mul_smul,Matrix.smul_mul,show B*X*A=0 from x,smul_zero]

theorem amplitude_test [Nonempty I] :
    (∃ U, allowed H U ∧ selectable D (channel U) ∧ B*U*A≠0) ↔
      ∃ X, X ∈ options D H ∧ B*X*A≠0 :=
  possible (P:=noTransfer A B)

end ClockFlow.Conserving
