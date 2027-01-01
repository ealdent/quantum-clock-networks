import ClockFlow.ScheduleChain

/-! A descending search for a schedule. Reading a chain backwards
removes labels in batches. The endpoint need not be empty. -/
noncomputable section
namespace ClockFlow.Schedule
open Finset
variable {J : Type*} [Fintype J] [DecidableEq J] {A B U V Z : Finset J}
  {C : Finset J → Prop} {m n k : ℕ}

def reach (C : Finset J → Prop) (m : ℕ) (A B : Finset J) :=
  ∃ (n : ℕ) (f : ℕ → Finset J), 0<n ∧ f 0=B ∧ f n=A ∧ (∀ k≤n, C (f k)) ∧
    ∀ k<n, f k ⊆ f (k+1) ∧ (f (k+1) \ f k).card ≤ m

omit [Fintype J] in
theorem rest (h : C A) (m : ℕ) : reach C m A A := by
  exact ⟨1,fun _ => A,by decide,rfl,rfl,fun _ _ => h,fun _ _ =>
    ⟨Finset.Subset.refl _,by simp⟩⟩

omit [Fintype J] in
theorem add_step (a : C A) (s : B ⊆ A) (w : (A \ B).card ≤ m)
    (r : reach C m B Z) : reach C m A Z := by
  obtain ⟨n,f,n0,l,t,h,d⟩ := r
  let g := fun k => if k≤n then f k else A
  refine ⟨n+1,g,by omega,by simp [g,l],by simp [g],?_,?_⟩
  · intro k _
    by_cases e : k≤n
    · simpa only [g,if_pos e] using h k e
    simpa only [g,if_neg e] using a
  intro k e
  by_cases q : k=n
  · subst k
    simpa [g,t] using And.intro s w
  have u : k<n := by omega
  simpa only [g,if_pos u.le,if_pos (show k+1≤n from u)] using d k u

theorem reach_iff :
    reach C m univ ∅ ↔ ∃ n, ∃ d : Chain J n, d.valid C ∧ d.width m := by
  constructor
  · rintro ⟨n,f,n0,l,t,h,d⟩
    exact ⟨n,⟨f,n0,l,t,fun k e => (d k e).1⟩,h,fun k e => (d k e).2⟩
  rintro ⟨n,d,h,w⟩
  exact ⟨n,d.atCut,d.pos,d.start,d.stop,h,fun k e => ⟨d.grow k e,w k e⟩⟩

end ClockFlow.Schedule
