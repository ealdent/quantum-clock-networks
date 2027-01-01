import ClockFlow.OrderAlternatives

/-! Coarsening twice is the same as composing the label maps.
This lemma applies both to positive operators and to ordinary probabilities. -/
noncomputable section
namespace ClockFlow.Schedule
open Matrix Finset Conserving Tag Order
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I S L D : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {n k : ℕ} {p : L} {E : D → Operator I} {K : S → L → Operator I}

variable {R : Type*} [AddCommMonoid R]

def group (f : L → L) (w : L → R) (a : L) := ∑ l, if f l=a then w l else 0

theorem group_id (w : L → R) : group id w=w := by
  funext l
  simp [group]

theorem group_const (p : L) (w : L → R) (l : L) :
    group (fun _ => p) w l=if p=l then ∑ i, w i else 0 := by
  by_cases h : p=l <;> simp [group,h]

theorem group_comp (f g : L → L) (w : L → R) :
    group f (group g w)=group (f ∘ g) w := by
  funext l
  have distribute (i : L) : (if f i=l then group g w i else 0) =
      ∑ j, if f i=l then (if g j=i then w j else 0) else 0 := by
    by_cases h : f i=l <;> simp [group,h]
  rw [group,group]
  simp_rw [distribute]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_eq_single (g j)]
  · simp
  · intro i _ h
    simp [Ne.symm h]
  simp

theorem collapse {f g : L → L} (h : ∀ l, f (g l)=f l) (w : L → R) :
    group f (group g w)=group f w := by
  rw [group_comp,show f ∘ g=f from funext h]

theorem reduced {f g : L → L} {w v : L → R}
    (h : ∀ l, f (g l)=f l) (t : group g w=group g v) :
    group f w=group f v := by
  rw [← collapse h w,t,collapse h v]

theorem group_sum (f : L → L) (w : L → R) : ∑ i, group f w i = ∑ i, w i := by
  rw [show (∑ i, group f w i) = ∑ i, ∑ j, if f j=i then w j else 0 from rfl,sum_comm]
  simp

end ClockFlow.Schedule
