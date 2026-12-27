import ClockFlow.StaticCoordinates

/-! Hermiticity fixes the other triangle, then normalization restores the omitted diagonal. -/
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

omit [Fintype I] [DecidableEq I] in
theorem real_diag (x : X.IsHermitian) (i : I) : (X i i).im=0 := by
  have g := congrArg Complex.im (exchange x i i)
  rw [Complex.conj_im] at g
  linarith

omit [DecidableEq I] in
theorem read_diag (x : X.IsHermitian) (y : Y.IsHermitian) (i : I)
    (h : entry X i i=entry Y i i) : X i i=Y i i := by
  simp only [entry,beforeEq,le_refl,if_true] at h
  exact Complex.ext h ((real_diag x i).trans (real_diag y i).symm)

omit [DecidableEq I] in
theorem last_diag (a : trace X=trace Y) (o : I) (h : ∀ i, i≠o → X i i=Y i i) :
    X o o=Y o o := by
  classical
  change ∑ i, X i i=∑ i, Y i i at a
  have f : ∑ i ∈ univ.erase o, X i i=∑ i ∈ univ.erase o, Y i i :=
    sum_congr rfl fun i b => h i (mem_erase.mp b).1
  rw [← sum_erase_add _ _ (mem_univ o),← sum_erase_add _ (fun i => Y i i) (mem_univ o),f] at a
  exact add_left_cancel a

theorem recover (o : I) (x : density X) (y : density Y) (e : encode o X=encode o Y) : X=Y := by
  have h (i j : I) (a : (i,j)≠(o,o)) : entry X i j=entry Y i j :=
    congrFun e ⟨(i,j),a⟩
  have t (i : I) (z : i≠o) : X i i=Y i i :=
    read_diag x.1.isHermitian y.1.isHermitian i (h _ _ (by simp [z]))
  ext i j : 1
  by_cases q : i=j
  · subst j
    by_cases b : i=o
    · subst i
      exact last_diag (x.2.trans y.2.symm) o t
    exact t i b
  have n : (i,j)≠(o,o) := fun z => q ((congrArg Prod.fst z).trans (congrArg Prod.snd z).symm)
  have m : (j,i)≠(o,o) := fun z => n (congrArg Prod.swap z)
  exact read_off x.1.isHermitian y.1.isHermitian q (h i j n) (h j i m)

end ClockFlow.StaticTest
