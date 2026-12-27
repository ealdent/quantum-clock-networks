import ClockFlow.StaticCompact

/-! Fixed static constraints. Equal operators on both sides impose stationarity. A zero on the right imposes a kernel constraint. -/
noncomputable section
namespace ClockFlow.StaticTest
open Finset Module Matrix Conserving
open GroundRelation (density)
open Tag (weight)
open Answer (dot)
open scoped ComplexOrder MatrixOrder
variable {T I G : Type*} [Fintype I] [DecidableEq I] {X Y R U A B : Operator I}
  {H : G → Operator I} {W : Set (Operator I)} {F : T → Operator I} {p δ : T → ℝ}
variable {P : G → Operator I}
open scoped Matrix.Norms.L2Operator

def states (H P : G → Operator I) := {R : Operator I | density R ∧ ∀ g, H g*R=R*P g}

def stationary (H : G → Operator I) := states H H

def supported (H : G → Operator I) := states H (fun _ => 0)

omit [DecidableEq I] in
theorem commutes : R ∈ stationary H ↔ density R ∧ ∀ g, Commute (H g) R := Iff.rfl

omit [DecidableEq I] in
theorem kernel : R ∈ supported H ↔ density R ∧ ∀ g, H g*R=0 := by
  simp only [supported,states,Set.mem_setOf_eq,Matrix.mul_zero]

omit [DecidableEq I] in
theorem closed (H P : G → Operator I) : IsClosed {R | ∀ g, H g*R=R*P g} := by
  rw [Set.setOf_forall]
  apply isClosed_iInter
  intro g
  exact isClosed_eq (continuous_const.matrix_mul continuous_id)
    (continuous_id.matrix_mul continuous_const)

omit [DecidableEq I] in
theorem mix (H P : G → Operator I) : Convex ℝ (states H P) := by
  rintro X ⟨⟨x,w⟩,h⟩ Y ⟨⟨y,v⟩,k⟩ a b i j g
  refine ⟨⟨(x.smul i).add (y.smul j),?_⟩,?_⟩
  · rw [trace_add,trace_smul,trace_smul,w,v,← add_smul,g,one_smul]
  intro t
  rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.smul_mul,h,k]

theorem model (h : (states H P).Nonempty) : Model (states H P) :=
  ⟨h,(compact I).inter_right (closed H P),mix _ _⟩

def test (A : Operator I) : Operator I →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => dot X A
      map_add' := fun X Y => by simp [dot,Matrix.add_mul]
      map_smul' := fun a X => by simp [dot,trace_smul] }

theorem test_eq (A X : Operator I) : test A X=(trace (X*A)).re := rfl

end ClockFlow.StaticTest
