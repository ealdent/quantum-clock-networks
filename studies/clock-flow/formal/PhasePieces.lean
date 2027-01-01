import ClockFlow.PhaseSupport

/-! Finite decompositions into common phase sectors of a list of candidate operations. -/
noncomputable section
namespace ClockFlow.PhaseLaw
open Matrix Finset Conserving
open Order (archive stack)
open Tag (complete weight)
open Coherence (superpose rangeTest)
open Answer (dot)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L D : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {R A U V X : Operator I} {K T : L → Operator I} {z : ℂ}
variable {G : Type*} {F : G → Operator I} {s : Finset G}

def scalarOn (U X : Operator I) := ∃ z : ℂ, ‖z‖=1 ∧ U*X=z • X

structure Pieces (s : Finset G) (F : G → Operator I) (R : Operator I)
    (D : Type) [Fintype D] (W : D → Operator I) : Prop where
  pos : ∀ d, 0≤W d
  add : ∑ d, W d=R
  support : ∀ B : Operator I, B*R=0 → ∀ d, B*W d=0
  preserve : ∀ A, Commute A R → (∀ i ∈ s, Commute A (F i)) → ∀ d, Commute A (W d)
  known : ∀ i ∈ s, ∀ d, scalarOn (F i) (W d)

def splits (s : Finset G) (F : G → Operator I) (R : Operator I) :=
  ∃ D : Type, ∃ _ : Fintype D, ∃ W, Pieces s F R D W

def compatible (F : G → Operator I) (R : Operator I) :=
  (∀ i, Commute (F i) R) ∧ ∀ i j, F i*F j*R=F j*F i*R

omit [DecidableEq I] in
theorem empty (F : G → Operator I) (r : 0≤R) : splits ∅ F R := by
  exact ⟨Unit,inferInstance,fun _ => R,fun _ => r,by simp,fun _ h _ => h,
    fun _ c _ _ => c,by simp⟩

theorem smaller (u : ∀ i, F i ∈ unitary (Operator I)) (c : compatible F R)
    (j : G) (d : Values (F j)) : compatible F (part (F j) R d) := by
  refine ⟨fun i => refines (u j) (c.1 j) d (c.2 i j) (c.1 i),?_⟩
  intro i k
  rw [on_right (u j) (c.1 j),← Matrix.mul_assoc,← Matrix.mul_assoc (F k*F i),c.2 i k]

end ClockFlow.PhaseLaw
