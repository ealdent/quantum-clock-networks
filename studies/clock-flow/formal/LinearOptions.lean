import ClockFlow.LinearSpan

/-! Two nested systems of linear equations. Data defining
the coordinate symmetries and the charges that every move must
preserve are different inputs. -/
noncomputable section
namespace ClockFlow.Conserving
open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {U V A B X Y Q : Operator I} {K L : Type*} {D : K → Operator I} {H : L → Operator I}

def symmetries (D : K → Operator I) := central (adjoints D)
def tests (D : K → Operator I) (H : L → Operator I) :=
  (symmetries D : Set (Operator I)) ∪ adjoints H
def options (D : K → Operator I) (H : L → Operator I) := central (tests D H)

theorem tests_adj (D : K → Operator I) (H : L → Operator I) :
    selfClosed (tests D H) :=
  (with_adj D).central.union (with_adj H)

theorem one_test : X ∈ central {Q} ↔ Commute X Q := by simp [central_iff]

theorem commutes_all :
    (∀ V, allowed D V → Commute V U) ↔
    ∀ X ∈ symmetries D, Commute U X := by
  constructor
  · intro h X x
    have b : symmetries D ≤ central {U} := by
      apply (span_test (with_adj D)).mp
      exact fun V v p => one_test.mpr (h _ (allowed_iff.mpr ⟨v,p⟩))
    exact (one_test.mp (b x)).symm
  exact fun h V v => (h V (allowed_iff.mp v).2).symm

theorem option_iff [Nonempty I] :
    allowed H U ∧ selectable D (channel U) ↔ U ∈ unitary (Operator I) ∧ U ∈ options D H := by
  constructor
  · rintro ⟨a,k⟩
    refine ⟨a.1,?_⟩
    rintro Q (q|q)
    · exact commutes_all.mp ((matrix_criterion a.1).mp k) _ q
    exact central_iff.mp (allowed_iff.mp a).2 _ q
  rintro ⟨u,h⟩
  exact ⟨allowed_iff.mpr ⟨u,fun _ p => central_iff.mp h _ (Or.inr p)⟩,
    (matrix_criterion u).mpr (commutes_all.mpr fun _ p => central_iff.mp h _ (Or.inl p))⟩

variable {P : Submodule ℂ (Operator I)}

theorem possible [Nonempty I] :
    (∃ U, allowed H U ∧ selectable D (channel U) ∧ U ∉ P) ↔
      ∃ X, X ∈ options D H ∧ X ∉ P := by
  rw [options,← linear_test (tests_adj D H)]
  exact exists_congr fun _ => by rw [← and_assoc,← and_assoc,option_iff,options]

end ClockFlow.Conserving
