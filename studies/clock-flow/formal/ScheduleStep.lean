import ClockFlow.SchedulePlan

/-! The effect of a previous record is the sum of all of its
refinements. Conversely such a sum permits a conserving refinement. -/
noncomputable section
namespace ClockFlow.Schedule
open Matrix Finset Conserving Tag Order
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I S L D : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {n k : ℕ} {p : L} {E : D → Operator I} {K : S → L → Operator I}
variable {d : Plan S L n p} {M : ℕ → S → L → Operator I}

omit [DecidableEq I] in
theorem route_gram (f : L → L) (N : L → Operator I) (b : L) :
    gram (route f N b)=group f (fun a => (N a)ᴴ*N a) b := by
  apply sum_congr rfl
  intro a _
  by_cases t : f a=b <;> simp [route,t]

omit [DecidableEq I] in
theorem cut_gram (d : Plan S L n p) (K : S → L → Operator I) (s : S) (h : k<n)
    {N : L → Operator I} (r : ∀ a, (N a)ᴴ*N a=partialEffect d K (k+1) s a) (b : L) :
    gram (route (d.record k) N b)=partialEffect d K k s b := by
  rw [route_gram,show (fun a => (N a)ᴴ*N a)=partialEffect d K (k+1) s from funext r,
    step_sum d h]

omit [DecidableEq I] [Fintype L] in
theorem neutral_route {N : L → Operator I} (m : ∀ a i, Commute (N a) (E i))
    (f : L → L) (b : L) :
    preserves E (neutral L E) (route f N b) := by
  intro i a
  unfold route
  split
  · exact (m a i).symm.eq
  rw [Matrix.mul_zero,Matrix.zero_mul]

theorem refine_at (d : Plan S L n p) (K : S → L → Operator I) (s : S) (h : k<n)
    (e : ∀ i, (E i).IsHermitian) {N : L → Operator I}
    (m : ∀ a i, Commute (N a) (E i))
    (r : ∀ a, (N a)ᴴ*N a=partialEffect d K (k+1) s a)
    (b : L) {X : Operator I} (x : ∀ i, Commute X (E i))
    (q : Xᴴ*X=partialEffect d K k s b) :
    realizes p (neutral L E) X (route (d.record k) N b) := by
  apply (Order.factor (fun _ => rfl) e (fun i _ => e i) (neutral_route m _ _) x).mpr
  exact (cut_gram d K s h r b).trans q.symm

end ClockFlow.Schedule
