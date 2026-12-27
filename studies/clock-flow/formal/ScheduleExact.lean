import ClockFlow.ScheduleRoot

/-! All the cut tests together are sufficient for one implementation,
with the same operation used across settings that the cut cannot distinguish. -/
noncomputable section
namespace ClockFlow.Schedule
open Matrix Finset Conserving Tag Order
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I S L D : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {n k : ℕ} {p : L} {E : D → Operator I} {K : S → L → Operator I}
variable {d : Plan S L n p} {M : ℕ → S → L → Operator I}

theorem branch_depends (w : passes d K) (k : ℕ) (h : k≤n) {s t : S}
    (e : d.input k s=d.input k t) : branch d K k s=branch d K k t := by
  by_cases f : k=n
  · subst k
    rw [d.known,id_eq,id_eq] at e
    rw [e]
  have m := (w k h s).trans ((congrArg (partialEffect d K k) e).trans (w k h t).symm)
  funext a
  rw [branch,branch,if_neg f,if_neg f,m]

theorem canonical (w : passes d K) (t : completeAt K)
    (h : ∀ i, (E i).IsHermitian) (g : neutralAt E K) :
    run d E K (branch d K) := by
  refine ⟨fun s => ?_,fun s => ?_,?_⟩
  · funext a
    simp [branch,d.pos.ne]
  · funext a
    simp [branch]
  intro k hk r b
  obtain ⟨V,v,m⟩ := refine_at d K r hk h (branch_commute d h g (k+1) r)
    (branch_gram d t (k+1) r) b (branch_commute d h g k r b) (branch_gram d t k r b)
  refine ⟨V,v,?_⟩
  intro s a l
  subst r
  have u := branch_depends w k (le_of_lt hk) (d.stepIn k hk s).symm
  have f := branch_depends w (k+1) hk (d.stable (k+1) hk s).symm
  rw [u,f]
  exact m l

theorem exact_test (d : Plan S L n p) (t : completeAt K)
    (h : ∀ i, (E i).IsHermitian) (g : neutralAt E K) :
    feasible d E K ↔ passes d K :=
  ⟨necessary,fun w => ⟨_,canonical w t h g⟩⟩

theorem passive (d : Plan S L n p) (t : completeAt K)
    (h : ∀ i, (E i).IsHermitian) (g : neutralAt E K)
    (fixed : ∀ s r, K s=K r) : feasible d E K := by
  apply (exact_test d t h g).mpr
  intro k _ s
  unfold partialEffect effects
  rw [fixed s (d.input k s)]

end ClockFlow.Schedule
