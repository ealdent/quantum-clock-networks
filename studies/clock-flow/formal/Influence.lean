import ClockFlow.Timeline

/-! A common witness of changes detects a line. A nonzero contrast is
read on one qubit, without assigning any clock reading to a date. -/
noncomputable section
namespace ClockFlow.Bonds
open Finset
variable {P V G : Type*} {D : P → Finset V} {l : List P} {v : V}

section
variable [DecidableEq P]

def one (i : P) (g : G → G) (j : P) := if i = j then g else (id : G → G)

theorem one_action (i : P) (g : G → G) (w : l.Nodup) (u : G) :
    run (one i g) l u = if i ∈ l then g u else u := by
  induction l generalizing u with
  | nil => simp [run]
  | cons j t ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp w
    rw [run,ih b]
    by_cases ij : i=j
    · subst j; simp [one,a]
    simp [one,ij]

theorem Word.influence (w : Word D v l) (i : P) (g : G → G) (u : G) (ne : g u ≠ u) :
    run (one i g) l u ≠ u ↔ v ∈ D i := by
  rw [one_action i g w.nd,← w.covers i]
  by_cases p : i ∈ l <;> simp [p,ne]

end

variable [Fintype P] [DecidableEq V] [Fintype V] {L : Law V}
    {E : P → Bond V}

/-- The product law includes full normalization at arbitrary input
and the possibility of genuinely incomparable interventions. -/
def Inferred (L : Law V) (F : P → Bond V) (o : V) (D : P → Finset V) :=
  Family L F o D ∧
  (Fintype.card P + 1 ≤ Fintype.card V) ∧
  (Overlap D ↔ ∃! t, Timeline D t) ∧
  (∀ v, ∃! l, Word D v l) ∧
  ∀ (G : Type) [NormedAddCommGroup G] [InnerProductSpace ℂ G] (U : P → G ≃ₗᵢ[ℂ] G),
    (∀ u : G, ∃! X, X o = u ∧ Program L F U X) ∧
    ∀ X : V → G, (Program L F U X ↔ Follows D U X (X o)) ∧
      (Program L F U X → ∀ v, ‖X v‖ = ‖X o‖)

theorem Family.inference {o} (h : Simple L) (p : Family L E o D) : Inferred L E o D := by
  refine ⟨p,p.cost,p.timeline,?_,?_⟩
  · intro v
    obtain ⟨l,w⟩ := p.word v
    exact ⟨l,w,fun _ t => t.unique w⟩
  intro G _ _ U
  exact ⟨arbitrary_input h p U,fun _ => ⟨program_iff h p,fun w => input_independent w h p⟩⟩

theorem local_experiment (h : Simple L) (p : Challenges L E) (o : V) :
    ∃ (F : P → Bond V) (D : P → Finset V),
      (∀ i, F i = E i ∨ F i = reverse (E i)) ∧ Inferred L F o D := by
  obtain ⟨F,D,m,c⟩ := from_challenges h p o
  exact ⟨F,D,m,c.inference h⟩

theorem spectral_experiment (h : Simple L) (all : Complete L E)
    (p : ∀ i, Probe L (E i) Complex.I ∧ Probe L (E i) (-Complex.I)) (o : V) :
    ∃ (F : P → Bond V) (D : P → Finset V),
      (∀ i, F i = E i ∨ F i = reverse (E i)) ∧ Inferred L F o D ∧
      (∀ u v l, Word D u l → Word D v l → u = v) ∧ Function.Bijective (endpoints o F) := by
  obtain ⟨_,F,D,m,c,b⟩ := full_tree h all p o
  exact ⟨F,D,m,c.inference h,fun _ _ _ => c.same_place b.2,b⟩

end ClockFlow.Bonds
