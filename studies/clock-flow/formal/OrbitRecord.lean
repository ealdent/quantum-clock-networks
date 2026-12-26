import ClockFlow.OrbitMixed

/-! All devices consistent with one exact table of input-output
pairs form a coset. The residual freedom depends only on the inputs. -/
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

def table (D : K → Operator I) (H : L → Operator I)
    (f g : P → Operator I) (U : Operator I) :=
  allowed (constraints D H) U ∧ ∀ i, channel U (f i)=g i

def recorded (D : K → Operator I) (H : L → Operator I)
    (f : P → Operator I) : (↥(tests D H) ⊕ P) → Operator I :=
  Sum.elim (constraints D H) f

theorem table_test [Nonempty I] : table D H f g U ↔
    allowed H U ∧ selectable D (channel U) ∧ ∀ i, channel U (f i)=g i := by
  rw [table,both,and_assoc]

theorem recorded_test : allowed (recorded D H f) U ↔ table D H f f U := by
  constructor
  · intro a
    exact ⟨⟨a.1,fun k => a.2 (.inl k)⟩,fun i => (fixed a.1).mpr (a.2 (.inr i))⟩
  rintro ⟨a,h⟩
  refine ⟨a.1,?_⟩
  rintro (k|i)
  · exact a.2 k
  exact (fixed a.1).mp (h i)

theorem channel_cancel (u : U ∈ unitary (Operator I)) (X : Operator I) :
    channel Uᴴ (channel U X)=X := by
  rw [← compose,before u]
  simp [channel]

theorem table.more (a : table D H f g U) (b : allowed (recorded D H f) V) :
    table D H f g (U*V) := by
  obtain ⟨v,k⟩ := recorded_test.mp b
  exact ⟨a.1.mul v,fun i => by rw [compose,k,a.2]⟩

theorem table.ratio (a : table D H f g U) (b : table D H f g V) :
    allowed (recorded D H f) (Uᴴ*V) := by
  rw [recorded_test]
  exact ⟨a.1.adj.mul b.1,fun i => by rw [compose,b.2,← a.2,channel_cancel a.1.1]⟩

theorem table.coset (a : table D H f g U) :
    table D H f g V ↔ ∃ R, allowed (recorded D H f) R ∧ V=U*R := by
  constructor
  · exact fun b => ⟨_,a.ratio b,by rw [← Matrix.mul_assoc,after a.1.1,Matrix.one_mul]⟩
  rintro ⟨_,r,rfl⟩
  exact a.more r

end ClockFlow.Conserving
