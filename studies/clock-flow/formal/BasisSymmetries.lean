import ClockFlow.LinearMove

/-! A collection of diagonal data separates the basis labels.
Off-diagonal entries of all the data generate an undirected graph. -/
noncomputable section
namespace ClockFlow.Conserving
open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {U V A B X Y Q : Operator I} {K L : Type*} {D : K → Operator I} {H : L → Operator I}
variable {x : I → ℂ} {i j : I} {e : L → I → ℂ}

def distinguishes (D : K → Operator I) :=
  ∀ i j, i≠j → ∃ k x, D k=diagonal x ∧ x i≠x j

inductive linked (D : K → Operator I) : I → I → Prop where
  | refl (i : I) : linked D i i
  | edge (k : K) {i j} : D k i j≠0 → linked D i j
  | symm {i j} : linked D i j → linked D j i
  | trans {i j l} : linked D i j → linked D j l → linked D i l

theorem diagonal_test :
    Commute (diagonal x) A ↔ ∀ i j, A i j ≠ 0 → x i=x j := by
  constructor
  · intro h i j p
    have g := congrArg (fun V : Operator I => V i j) h.eq
    simp only [diagonal_mul,mul_diagonal] at g
    exact mul_right_cancel₀ p (g.trans (mul_comm _ _))
  intro h
  rw [Commute,SemiconjBy]
  ext i j : 1
  rw [diagonal_mul,mul_diagonal]
  by_cases p : A i j=0
  · rw [p,mul_zero,zero_mul]
  rw [h i j p,mul_comm]

theorem diagonal_form (d : distinguishes D) (a : A ∈ symmetries D) :
    A=diagonal (fun i => A i i) := by
  ext i j : 1
  by_cases n : i=j
  · subst j; rw [diagonal_apply_eq]
  obtain ⟨k,x,b,p⟩ := d i j n
  have h : Commute A (diagonal x) :=
    central_iff.mp a _ ⟨k,Or.inl b.symm⟩
  rw [diagonal_apply_ne _ n]
  exact by_contra fun m => p (diagonal_test.mp h.symm i j m)

theorem graph_symmetry :
    diagonal x ∈ symmetries D ↔ ∀ i j, linked D i j → x i=x j := by
  constructor
  · intro h i j z
    induction z with
    | refl => rfl
    | edge k p =>
      have a : Commute (diagonal x) (D k) := central_iff.mp h _ ⟨k,Or.inl rfl⟩
      exact diagonal_test.mp a _ _ p
    | symm _ u => exact u.symm
    | trans _ _ u v => exact u.trans v
  intro h
  rintro _ ⟨k,rfl|rfl⟩
  · exact diagonal_test.mpr fun _ _ p => h _ _ (.edge k p)
  exact diagonal_test.mpr fun _ _ p => h _ _ (.symm (.edge k (by simpa using p)))

end ClockFlow.Conserving
