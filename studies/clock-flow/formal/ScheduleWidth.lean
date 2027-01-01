import ClockFlow.ScheduleCore

/-! Local obstructions exactly characterize the minimum simultaneous
batch size needed by a candidate schedule. -/
noncomputable section
namespace ClockFlow.Schedule
open Finset
variable {J : Type*} [Fintype J] [DecidableEq J] {A B U V Z : Finset J}
  {C : Finset J → Prop} {m n k : ℕ}

omit [Fintype J] in
theorem find_terminal (m : ℕ) (a : C A) :
    ∃ B, reach C m A B ∧ terminal C m B := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases t : terminal C m A
    · exact ⟨A,rest a m,t⟩
    have k : ¬∀ B, C B → B ⊆ A → (A \ B).card ≤ m → A ⊆ B :=
      fun k => t ⟨a,k⟩
    push_neg at k
    obtain ⟨B,b,s,w,n⟩ := k
    obtain ⟨Z,r,z⟩ := ih B ⟨s,n⟩ b
    exact ⟨Z,add_step a s w r,z⟩

theorem empty_core (c : Family C) :
    reach C m univ ∅ ↔ ∀ A, terminal C m A → A=∅ := by
  constructor
  · intro r A a
    exact Finset.eq_empty_iff_forall_notMem.mpr fun _ h =>
      notMem_empty _ (a.survives c (subset_univ _) r h)
  intro u
  obtain ⟨Z,r,t⟩ := find_terminal m c.all
  rwa [u _ t] at r

def removes (C : Finset J → Prop) (m : ℕ) :=
  ∀ A, C A → A≠∅ → ∃ B, C B ∧ B ⊂ A ∧ (A \ B).card ≤ m

theorem local_test (c : Family C) :
    (∃ n, ∃ d : Chain J n, d.valid C ∧ d.width m) ↔ removes C m := by
  rw [← reach_iff,empty_core c]
  constructor
  · intro u A a n
    by_contra! h
    exact n (u A ⟨a,fun B b s w => by
      by_contra d
      exact (not_lt_of_ge w) (h B b ⟨s,d⟩)⟩)
  intro h A a
  by_contra n
  obtain ⟨B,b,s,w⟩ := h A a.1 n
  exact s.2 (a.2 _ b s.1 w)

end ClockFlow.Schedule
