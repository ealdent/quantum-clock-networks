import ClockFlow.ScheduleDecision

/-! The smallest allowed number of new settings per step is decided
entirely by the static marginal effects, under the given control assumptions. -/
noncomputable section
namespace ClockFlow.Schedule
open Matrix Finset Conserving Tag Order
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {J S L I D R : Type*} [DecidableEq J] [Fintype J] [Fintype L] [DecidableEq L]
  [Fintype I] [DecidableEq I] [AddCommMonoid R]
  {A B : Finset J} {C : Finset J → Prop} {n : ℕ}
  {E : D → Operator I} {K : (J → S) → (J → L) → Operator I}
  {w : (J → S) → (J → L) → R} {s : S} {p : L}

def realizesWithin (K : (J → S) → (J → L) → Operator I)
    (s : S) (p : L) (E : D → Operator I) (m : ℕ) :=
  ∃ n, ∃ d : Chain J n, feasible (d.plan s p) E K ∧ d.width m

theorem budget_test (k : completeAt K) (h : ∀ i, (E i).IsHermitian) (g : neutralAt E K)
    (s : S) (p : L) (m : ℕ) :
    realizesWithin K s p E m ↔ removes (autonomous s p (effects K)) m := by
  simp only [realizesWithin,chain_test _ s p k h g]
  exact local_test (quantum_family s p k)

theorem obstruction (k : completeAt K) (h : ∀ i, (E i).IsHermitian) (g : neutralAt E K)
    (s : S) (p : L) (m : ℕ) :
    ¬realizesWithin K s p E m ↔
    ∃ A, A≠∅ ∧ terminal (autonomous s p (effects K)) m A := by
  rw [budget_test k h g,← local_test (quantum_family s p k),
    ← reach_iff,empty_core (quantum_family s p k)]
  push_neg
  exact exists_congr fun A => and_comm

theorem one_at_a_time (k : completeAt K) (h : ∀ i, (E i).IsHermitian) (g : neutralAt E K)
    (s : S) (p : L) :
    realizesWithin K s p E 1 ↔
    ∀ A, autonomous s p (effects K) A → A≠∅ →
      ∃ j ∈ A, autonomous s p (effects K) (A.erase j) := by
  rw [budget_test k h g]
  constructor
  · intro r A a n
    obtain ⟨B,b,u,e⟩ := r _ a n
    obtain ⟨j,m,t⟩ := not_subset.mp u.2
    have l : B ⊆ A.erase j := by
      intro i y
      exact mem_erase.mpr ⟨fun q => t (q ▸ y),u.1 y⟩
    have f := card_sdiff_add_card_eq_card u.1
    have y := card_erase_of_mem m
    have q := eq_of_subset_of_card_le l (by omega)
    exact ⟨j,m,q ▸ b⟩
  intro r A a n
  obtain ⟨j,m,y⟩ := r A a n
  refine ⟨_,y,erase_ssubset m,?_⟩
  have f := card_sdiff_add_card_eq_card (erase_subset j A)
  have l := card_erase_of_mem m
  omega

end ClockFlow.Schedule
