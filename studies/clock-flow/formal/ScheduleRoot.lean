import ClockFlow.ScheduleNeed

/-! Canonical intermediate branches from square roots of visible
effects. The final branches retain the specified phases. -/
noncomputable section
namespace ClockFlow.Schedule
open Matrix Finset Conserving Tag Order
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I S L D : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {n k : ℕ} {p : L} {E : D → Operator I} {K : S → L → Operator I}
variable {d : Plan S L n p} {M : ℕ → S → L → Operator I}

def branch (d : Plan S L n p) (K : S → L → Operator I) (k : ℕ) (s : S) (a : L) :=
  if k=n then K s a else
    if k=0 then ready p 1 a else CFC.sqrt (partialEffect d K k s a)

omit [DecidableEq I] in
theorem partial_gram (d : Plan S L n p) (K : S → L → Operator I)
    (k : ℕ) (s : S) (a : L) :
    partialEffect d K k s a=gram (route (d.record k) (K s) a) :=
  (route_gram _ _ _).symm

theorem branch_gram (d : Plan S L n p) (h : completeAt K)
    (k : ℕ) (s : S) (a : L) :
    (branch d K k s a)ᴴ * branch d K k s a=partialEffect d K k s a := by
  by_cases e : k=n
  · subst k
    rw [branch,if_pos rfl,finish_sum]
    rfl
  by_cases z : k=0
  · subst k
    rw [branch,if_neg e,if_pos rfl,begin_sum d h,ready]
    split <;> simp
  rw [branch,if_neg e,if_neg z,partial_gram,root_square]

theorem branch_commute (d : Plan S L n p) (h : ∀ i, (E i).IsHermitian)
    (g : neutralAt E K) (k : ℕ) (s : S) (a : L) (i : D) :
    Commute (branch d K k s a) (E i) := by
  unfold branch
  split
  · exact g s a i
  split
  · unfold ready
    split
    · exact Commute.one_left _
    exact Commute.zero_left _
  rw [partial_gram]
  exact root_commutes (neutral_route (g s) _ _) h (fun j _ => h j) i

end ClockFlow.Schedule
