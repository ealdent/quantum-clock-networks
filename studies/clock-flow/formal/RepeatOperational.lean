import ClockFlow.RepeatArchive

/-! Equality of all normalized record states is equivalent to equality
of the matrix expressions. A witness can always use just four labels. -/
noncomputable section
namespace ClockFlow.Repeat
open Matrix Finset Conserving Tag Answer
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I D : Type*} [Fintype I] [DecidableEq I] {H : D → Operator I}
  {U V X Y R Z A B P Q : Operator I}

def normalizedSame (H : D → Operator I) (R U V : Operator I) :=
  ∀ (L : Type) [Fintype L] (n : ℕ) (F : L → Expression I), (∀ l, uses H n (F l)) →
    (∀ X, allowed H X → complete (fun l => F l X)) →
      recordedState F U R=recordedState F V R

theorem normalizedSame.test (h : normalizedSame H R U V) (v : allowed H V) :
    repeats H R U V := by
  intro P a p
  rw [observed p,observed p]
  simp only [readout,h _ 1 (pair P V) (once a v) (fun _ u => pair_complete p v u)]

theorem normalized_criterion (u : allowed H U) (v : allowed H V) (r : 0 ≤ R)
    (w : R ∈ symmetries H) : normalizedSame H R U V ↔ identical H R U V :=
  ⟨fun h => (linear_criterion u v r w).mpr ((h.test v).linear r v),fun h _ _ _ _ f _ =>
    same_record h f⟩

theorem record_test (u : allowed H U) (v : allowed H V) (r : 0 ≤ R)
    (w : R ∈ symmetries H) : ¬normalizedSame H R U V ↔ possibleSignal H R U V := by
  rw [normalized_criterion u v r w,binary_criterion u v r w]

theorem no_inference (u : allowed H U) (v : allowed H V) (r : GroundRelation.density R)
    (w : R ∈ symmetries H) (e : ∀ i, (H i).IsHermitian)
    (b : ¬normalizedSame H R U V) :
    ∃ P ∈ symmetries H, IsStarProjection P ∧ disagree P (Vᴴ*V) R=0 ∧
    GroundRelation.density (recordedState (pair P V) U R) ∧
    (∀ i, Commute (blockDiagonal (fun _ : Bool × Bool => H i))
      (recordedState (pair P V) U R)) ∧
    0 < readout (pair P V) U R (true,false)+readout (pair P V) U R (false,true) := by
  obtain ⟨P,a,p,t,m⟩ := (record_test u v r.1.nonneg w).mp b
  obtain ⟨c,k⟩ := legal_record u r w e (once a v) (pair_complete p v u)
  exact ⟨P,a,p,t,c,k,by rw [← observed p]; exact m⟩

end ClockFlow.Repeat
