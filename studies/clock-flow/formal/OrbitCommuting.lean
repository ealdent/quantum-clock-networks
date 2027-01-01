import ClockFlow.OrbitDevices

/-! Any commuting family of Hermitian inputs already in the candidate
algebra fails to identify a channel unless every candidate is the identity. -/
noncomputable section
namespace ClockFlow.Conserving
open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {U V A B X Y Q : Operator I} {K L : Type*} {D : K → Operator I} {H : L → Operator I}
variable {S T : Set (Operator I)} {E F W R : Operator I}
open scoped ComplexOrder
variable {J : Type*} [Fintype J] [DecidableEq J] {M N : Matrix I J ℂ}
open scoped MatrixOrder
variable {P : Type*} {f g : P → Operator I}

theorem residual : X ∈ symmetries (recorded D H f) ↔
    X ∈ options D H ∧ X ∈ symmetries f := by
  constructor
  · intro h
    constructor
    · exact fun Y a => central_iff.mp h _ ⟨.inl ⟨Y,a⟩,Or.inl rfl⟩
    rintro _ ⟨i,rfl|rfl⟩
    · exact central_iff.mp h _ ⟨.inr i,Or.inl rfl⟩
    exact central_iff.mp h _ ⟨.inr i,Or.inr rfl⟩
  rintro ⟨a,b⟩ _ ⟨k,rfl|rfl⟩ <;> cases k with
  | inl p =>
    first | exact central_iff.mp a _ p.property
          | exact central_iff.mp a _ (tests_adj D H _ p.property)
  | inr i =>
    first | exact central_iff.mp b _ ⟨i,Or.inl rfl⟩
          | exact central_iff.mp b _ ⟨i,Or.inr rfl⟩

theorem commuting_inputs (p : ∀ i, (f i).IsHermitian)
    (c : ∀ i j, Commute (f i) (f j)) (d : ∀ i, f i ∈ options D H) :
    onlyScalars (symmetries (recorded D H f) : Set (Operator I)) ↔
      onlyScalars (options D H : Set (Operator I)) := by
  have b (i) : f i ∈ symmetries (recorded D H f) := by
    apply residual.mpr
    refine ⟨d i,?_⟩
    rintro _ ⟨j,rfl|rfl⟩
    · exact c i j
    rw [(p j).eq]
    exact c i j
  constructor
  · intro h X x A
    apply h X _ A
    refine residual.mpr ⟨x,?_⟩
    rintro _ ⟨i,rfl|rfl⟩
    · exact (h _ (b i) X).symm
    rw [(p i).eq]
    exact (h _ (b i) X).symm
  exact fun h _ a => h _ (residual.mp a).1

theorem all_idle [Nonempty I] :
    onlyScalars (options D H : Set (Operator I)) ↔
      ∀ U, allowed H U → selectable D (channel U) → channel U=id := by
  constructor
  · intro h U a b
    funext A
    exact (fixed a.1).mpr (h U (option_iff.mp ⟨a,b⟩).2 A)
  intro h X x A
  have g := (invariant_iff (D:=D) (H:=H) (A:=A)).mpr (fun U a b => congrFun (h U a b) A)
  exact (central_iff.mp g _ x).symm

end ClockFlow.Conserving
