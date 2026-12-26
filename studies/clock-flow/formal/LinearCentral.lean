import ClockFlow.LinearReal

/-! Commuting with a list and its adjoints is linear. For a
unitary it is equivalent to commuting with the list alone. -/
noncomputable section
namespace ClockFlow.Conserving
open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {U V A B X Y Q : Operator I} {K L : Type*} {D : K → Operator I} {H : L → Operator I}

def central (S : Set (Operator I)) : Submodule ℂ (Operator I) where
  carrier := {A | ∀ B ∈ S, Commute A B}
  zero_mem' _ _ := Commute.zero_left _
  add_mem' a b Q q := (a Q q).add_left (b Q q)
  smul_mem' c _ a Q q := (a Q q).smul_left c

def adjoints (D : K → Operator I) := {A | ∃ k, A=D k ∨ A=(D k)ᴴ}

def selfClosed (S : Set (Operator I)) := ∀ A ∈ S, Aᴴ ∈ S

variable {S T : Set (Operator I)}

theorem central_iff : X ∈ central S ↔ ∀ B ∈ S, Commute X B := Iff.rfl

omit [DecidableEq I] [Fintype I] in
theorem with_adj (D : K → Operator I) : selfClosed (adjoints D) := by
  rintro _ ⟨k,rfl|rfl⟩
  · exact ⟨k,Or.inr rfl⟩
  exact ⟨k,Or.inl (conjTranspose_conjTranspose _)⟩

omit [DecidableEq I] [Fintype I] in
theorem selfClosed.union (s : selfClosed S) (t : selfClosed T) : selfClosed (S ∪ T) := by
  rintro X (a|b)
  · exact Or.inl (s X a)
  exact Or.inr (t X b)

omit [DecidableEq I] in
theorem adjoint_test (h : Commute X Yᴴ) : Commute Xᴴ Y := by
  simpa only [conjTranspose_mul,conjTranspose_conjTranspose,Commute,SemiconjBy] using
    congrArg Matrix.conjTranspose h.eq.symm

theorem selfClosed.central (s : selfClosed S) : selfClosed ((Conserving.central S) : Set (Operator I)) := by
  intro X h Y y
  exact adjoint_test ((central_iff.mp h) _ (s Y y))

theorem allowed_iff :
    allowed D U ↔ U ∈ unitary (Operator I) ∧ U ∈ central (adjoints D) := by
  constructor
  · intro a
    refine ⟨a.1,?_⟩
    rintro _ ⟨k,rfl|rfl⟩
    · exact a.2 k
    have q := adjoint_test (a.adj.2 k).symm
    exact q.symm
  exact fun h => ⟨h.1,fun k => (central_iff.mp h.2) _ ⟨k,Or.inl rfl⟩⟩

end ClockFlow.Conserving
