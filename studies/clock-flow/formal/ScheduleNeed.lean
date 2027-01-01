import ClockFlow.ScheduleRun

/-! Run the probability normalization equations back from the final
output and compare that result with the dependence of each branch. -/
noncomputable section
namespace ClockFlow.Schedule
open Matrix Finset Conserving Tag Order
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I S L D : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {n k : ℕ} {p : L} {E : D → Operator I} {K : S → L → Operator I}
variable {d : Plan S L n p} {M : ℕ → S → L → Operator I}

theorem run.cut (v : run d E K M) (s : S) (k : ℕ) (h : k≤n) (a : L) :
    (M k s a)ᴴ * M k s a=partialEffect d K k s a := by
  induction h using Nat.decreasingInduction generalizing a with
  | self =>
    rw [v.2.1 s,finish_sum]
    rfl
  | of_succ k hk ih =>
    exact (v.one k hk s a).gram_eq.symm.trans (cut_gram d K s hk ih a)

theorem necessary (h : feasible d E K) : passes d K := by
  obtain ⟨M,v⟩ := h
  intro k hk s
  funext a
  rw [← v.cut _ _ hk,← v.cut _ _ hk,v.record_eq k hk (d.stable k hk s).symm]

end ClockFlow.Schedule
