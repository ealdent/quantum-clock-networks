import ClockFlow.BasisSymmetries

/-! Within each undirected data component keep only entries
whose endpoints agree on every conserved charge. -/
noncomputable section
namespace ClockFlow.Conserving
open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {U V A B X Y Q : Operator I} {K L : Type*} {D : K → Operator I} {H : L → Operator I}
variable {x : I → ℂ} {i j : I} {e : L → I → ℂ}

def permitted (D : K → Operator I) (e : L → I → ℂ) (i j : I) :=
  linked D i j ∧ ∀ l, e l i=e l j

def charges (e : L → I → ℂ) (l : L) : Operator I := diagonal (e l)

omit [Fintype I] [DecidableEq I] in
theorem permitted.symm (a : permitted D e i j) : permitted D e j i :=
  ⟨a.1.symm,fun _ => (a.2 _).symm⟩

omit [Fintype I] [DecidableEq I] in
theorem permitted.refl (D : K → Operator I) (e : L → I → ℂ) (i : I) : permitted D e i i :=
  ⟨.refl _,fun _ => rfl⟩

theorem necessary (q : X ∈ options D (charges e)) (n : X i j≠0) : permitted D e i j := by
  classical
  let x : I → ℂ := fun k => if linked D i k then 1 else 0
  have p : diagonal x ∈ symmetries D := by
    apply graph_symmetry.mpr
    intro a b w
    have r : linked D i a ↔ linked D i b :=
      ⟨fun t => t.trans w,fun t => t.trans w.symm⟩
    simp [x,r]
  have t : Commute X (diagonal x) := central_iff.mp q _ (Or.inl p)
  have u := diagonal_test.mp t.symm _ _ n
  constructor
  · by_contra h
    simp [x,linked.refl,h] at u
  intro l
  have a : Commute X (diagonal (e l)) :=
    central_iff.mp q _ (Or.inr ⟨l,Or.inl rfl⟩)
  exact diagonal_test.mp a.symm _ _ n

theorem graph_test (d : distinguishes D) :
    X ∈ options D (charges e) ↔ ∀ i j, X i j≠0 → permitted D e i j := by
  refine ⟨fun q _ _ => necessary q,?_⟩
  intro h Y y
  rcases y with g|⟨l,rfl|rfl⟩
  · have m := diagonal_form d g
    have p := graph_symmetry.mp (m ▸ g)
    rw [m]
    exact (diagonal_test.mpr fun i j n => p _ _ (h i j n).1).symm
  · exact (diagonal_test.mpr fun i j n => (h i j n).2 l).symm
  rw [charges,diagonal_conjTranspose]
  exact (diagonal_test.mpr fun i j n => congrArg star ((h i j n).2 l)).symm

end ClockFlow.Conserving
