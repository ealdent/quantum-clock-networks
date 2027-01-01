import ClockFlow.ScheduleRoute

/-! Any admissible terminal set survives every other removal process
which starts above it. Thus the terminal set is independent of past choices. -/
noncomputable section
namespace ClockFlow.Schedule
open Finset
variable {J : Type*} [Fintype J] [DecidableEq J] {A B U V Z : Finset J}
  {C : Finset J → Prop} {m n k : ℕ}

def terminal (C : Finset J → Prop) (m : ℕ) (A : Finset J) :=
  C A ∧ ∀ B, C B → B ⊆ A → (A \ B).card ≤ m → A ⊆ B

theorem terminal.step (c : Family C) (a : terminal C m A)
    (s : A ⊆ U) (v : C V) (w : (U \ V).card ≤ m) : A ⊆ V := by
  have b : A \ (A ∩ V) ⊆ U \ V := by
    intro j h
    obtain ⟨ha,n⟩ := mem_sdiff.mp h
    exact mem_sdiff.mpr ⟨s ha,fun hv => n (mem_inter.mpr ⟨ha,hv⟩)⟩
  exact (a.2 _ (c.meet a.1 v) inter_subset_left ((card_le_card b).trans w)).trans
    inter_subset_right

theorem terminal.survives (c : Family C) (a : terminal C m A)
    (s : A ⊆ U) (r : reach C m U V) : A ⊆ V := by
  obtain ⟨n,f,_,l,t,h,d⟩ := r
  have keep (k : ℕ) (b : k≤n) : A ⊆ f k := by
    induction b using Nat.decreasingInduction with
    | self => rwa [t]
    | of_succ k hk ih => exact a.step c ih (h k hk.le) (d k hk).2
  rw [← l]
  exact keep 0 (Nat.zero_le _)

theorem same_terminal (c : Family C) (a : terminal C m A) (b : terminal C m B)
    (r : reach C m univ A) (t : reach C m univ B) : A=B :=
  Subset.antisymm (a.survives c (subset_univ _) t) (b.survives c (subset_univ _) r)

end ClockFlow.Schedule
