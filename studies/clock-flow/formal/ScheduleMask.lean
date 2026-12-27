import ClockFlow.ScheduleExact

/-! Masking unread coordinates defines a cut on both settings and
records. Passing a cut is equality of the visible marginals. -/
noncomputable section
namespace ClockFlow.Schedule
open Matrix Finset Conserving Tag Order
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {J S L I D R : Type*} [DecidableEq J] [Fintype J] [Fintype L] [DecidableEq L]
  [Fintype I] [DecidableEq I] [AddCommMonoid R]
  {A B : Finset J} {C : Finset J → Prop} {n : ℕ}
  {E : D → Operator I} {K : (J → S) → (J → L) → Operator I}
  {w : (J → S) → (J → L) → R} {s : S} {p : L}

def hide (s : S) (A : Finset J) (x : J → S) (j : J) := if j ∈ A then x j else s

omit [Fintype J] in
theorem hide_sub (s : S) (h : A ⊆ B) (x : J → S) :
    hide s A (hide s B x)=hide s A x := by
  funext j
  by_cases m : j ∈ A
  · simp [hide,m,h m]
  simp [hide,m]

omit [Fintype J] in
theorem hide_inter (s : S) (A B : Finset J) (x : J → S) :
    hide s B (hide s A x)=hide s (A ∩ B) x := by
  funext j
  by_cases a : j ∈ A <;> by_cases b : j ∈ B <;> simp [hide,a,b]

omit [Fintype J] in
theorem hide_empty (s : S) :
    hide s (∅:Finset J)=(fun _ => (fun _ => s)) := by
  funext x j
  simp [hide]

theorem hide_all (s : S) : hide s (univ:Finset J)=id := by
  funext x j
  simp [hide]

def autonomous (s : S) (p : L) (w : (J → S) → (J → L) → R) (A : Finset J) :=
  ∀ x, group (hide p A) (w x)=group (hide p A) (w (hide s A x))

theorem restrict_eq (h : autonomous s p w A) (b : B ⊆ A) (x : J → S) :
    group (hide p B) (w x)=group (hide p B) (w (hide s A x)) :=
  reduced (hide_sub p b) (h x)

theorem autonomous_iff : autonomous s p w A ↔
    ∀ x y, (∀ j ∈ A, x j=y j) → group (hide p A) (w x)=group (hide p A) (w y) := by
  constructor
  · intro h x y m
    have r : hide s A x=hide s A y := by
      funext j
      by_cases a : j ∈ A
      · simp [hide,a,m j a]
      simp [hide,a]
    exact (h x).trans ((congrArg (fun z => group (hide p A) (w z)) r).trans (h y).symm)
  exact fun h x => h _ _ fun j a => by simp [hide,a]

end ClockFlow.Schedule
