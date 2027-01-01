import ClockFlow.BasisMismatch

/-! Include the stationary state as one further conserved observable.
Now only labels of equal population can exchange. -/
noncomputable section
namespace ClockFlow.Conserving
open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {U V A B X Y Q : Operator I} {K L : Type*} {D : K → Operator I} {H : L → Operator I}
variable {x : I → ℂ} {i j : I} {e : L → I → ℂ}

def keep (e : L → I → ℂ) (x : I → ℂ) : Option L → I → ℂ
  | none => x
  | some l => e l

omit [Fintype I] [DecidableEq I] in
theorem keep_test : permitted D (keep e x) i j ↔ permitted D e i j ∧ x i=x j := by
  constructor
  · exact fun h => ⟨⟨h.1,fun l => h.2 (some l)⟩,h.2 none⟩
  rintro ⟨h,t⟩
  refine ⟨h.1,?_⟩
  rintro (_|l)
  · exact t
  exact h.2 l

theorem keep_allowed : allowed (charges (keep e x)) U ↔
    allowed (charges e) U ∧ channel U (diagonal x)=diagonal x := by
  constructor
  · exact fun h => ⟨⟨h.1,fun l => h.2 (some l)⟩,(fixed h.1).mpr (h.2 none)⟩
  rintro ⟨u,t⟩
  refine ⟨u.1,?_⟩
  rintro (_|l)
  · exact (fixed u.1).mp t
  exact u.2 l

def occupations (p : I → ℝ) : I → ℂ := fun i => p i

theorem same_range [Nonempty I] (d : distinguishes D)
    {p : I → ℝ} (w : ∀ j, 0≤p j) (y : ℝ) :
    (∃ U, allowed (charges e) U ∧ selectable D (channel U) ∧
      channel U (diagonal (occupations p))=diagonal (occupations p) ∧ different p U=y) ↔
    y ∈ Set.Icc 0 (mobileMass D (keep e (occupations p)) p) := by
  rw [← mismatch_range d w]
  simp only [keep_allowed,and_assoc]
  exact exists_congr fun U => and_congr_right fun _ => and_left_comm

end ClockFlow.Conserving
