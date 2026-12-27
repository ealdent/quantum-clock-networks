import ClockFlow.ScheduleMask

/-! The admissible groups always form an intersection-closed family.
Neither the dimension nor the number of settings enters the argument. -/
noncomputable section
namespace ClockFlow.Schedule
open Matrix Finset Conserving Tag Order
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {J S L I D R : Type*} [DecidableEq J] [Fintype J] [Fintype L] [DecidableEq L]
  [Fintype I] [DecidableEq I] [AddCommMonoid R]
  {A B : Finset J} {C : Finset J → Prop} {n : ℕ}
  {E : D → Operator I} {K : (J → S) → (J → L) → Operator I}
  {w : (J → S) → (J → L) → R} {s : S} {p : L}

structure Family (C : Finset J → Prop) : Prop where
  empty : C ∅
  all : C univ
  meet : ∀ {A B}, C A → C B → C (A ∩ B)

theorem inter (a : autonomous s p w A) (b : autonomous s p w B) :
    autonomous s p w (A ∩ B) := by
  intro x
  exact (restrict_eq a inter_subset_left x).trans
    ((restrict_eq b inter_subset_right (hide s A x)).trans
      (congrArg (fun z => group (hide p (A ∩ B)) (w z)) (hide_inter s A B x)))

theorem family (s : S) (p : L) (h : ∀ x y, ∑ l, w x l=∑ l, w y l) :
    Family (autonomous s p w) := by
  refine ⟨?_,?_,fun a b => inter a b⟩
  · intro x
    funext l
    rw [hide_empty p,group_const,group_const,h x (hide s ∅ x)]
  intro x
  rw [hide_all s,id_eq]

theorem quantum_family (s : S) (p : L) (k : completeAt K) :
    Family (autonomous s p (effects K)) :=
  family s p (fun x y => (show ∑ l, effects K x l=1 from k x).trans
    (show ∑ l, effects K y l=1 from k y).symm)

end ClockFlow.Schedule
