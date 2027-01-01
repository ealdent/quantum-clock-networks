import ClockFlow.ScheduleWidth

/-! A common obstruction for every allowed sequence of small steps.
A nonempty terminal set has no proper autonomous subset within the budget. -/
noncomputable section
namespace ClockFlow.Schedule
open Finset
variable {J : Type*} [Fintype J] [DecidableEq J] {A B U V Z : Finset J}
  {C : Finset J → Prop} {m n k : ℕ}

theorem greedy (c : Family C) (m : ℕ) :
    ∃! Z, reach C m univ Z ∧ terminal C m Z := by
  obtain ⟨A,r,a⟩ := find_terminal m c.all
  exact ⟨A,⟨r,a⟩,fun B b => same_terminal c b.2 a b.1 r⟩

theorem greedy_answer (c : Family C) (z : terminal C m Z) (r : reach C m univ Z) :
    (∃ n, ∃ d : Chain J n, d.valid C ∧ d.width m) ↔ Z=∅ := by
  rw [← reach_iff]
  exact ⟨fun t => (empty_core c).mp t Z z, fun e => e ▸ r⟩

theorem greedy_residual (c : Family C) (h : reach C m univ U)
    (r : reach C m U Z) (z : terminal C m Z)
    (t : reach C m univ V) (v : terminal C m V) : Z=V := by
  have k := v.survives c (subset_univ _) h
  exact Finset.Subset.antisymm (z.survives c (subset_univ _) t) (v.survives c k r)

end ClockFlow.Schedule
