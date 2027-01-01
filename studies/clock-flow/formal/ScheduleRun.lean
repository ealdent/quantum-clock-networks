import ClockFlow.ScheduleStep

/-! The available settings enter only through the indicated cut.
Every step has a fresh ready pointer and may consult the previous label. -/
noncomputable section
namespace ClockFlow.Schedule
open Matrix Finset Conserving Tag Order
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I S L D : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {n k : ℕ} {p : L} {E : D → Operator I} {K : S → L → Operator I}
variable {d : Plan S L n p} {M : ℕ → S → L → Operator I}

def run (d : Plan S L n p) (E : D → Operator I) (K : S → L → Operator I)
    (M : ℕ → S → L → Operator I) :=
  (∀ s, M 0 s=ready p 1) ∧ (∀ s, M n s=K s) ∧
  ∀ k<n, ∀ r b, ∃ V, legal (neutral L E) V ∧
    ∀ s, d.input (k+1) s=r → ∀ a,
      branches p V a * M k s b=route (d.record k) (M (k+1) s) b a

def feasible (d : Plan S L n p) (E : D → Operator I) (K : S → L → Operator I) :=
  ∃ M, run d E K M

theorem run.record_eq (v : run d E K M) (k : ℕ) (h : k≤n) {s t : S}
    (q : d.input k s=d.input k t) : M k s=M k t := by
  induction k with
  | zero => rw [v.1,v.1]
  | succ k ih =>
    have g : d.input k s=d.input k t := by
      rw [← d.stepIn k h s,q,d.stepIn k h t]
    funext a
    obtain ⟨V,_,m⟩ := v.2.2 k h (d.input (k+1) s) (d.record k a)
    have l := m s rfl a
    have r := m t q.symm a
    simp only [route,if_true] at l r
    rw [← l,← r,ih (by omega) g]

theorem run.one (v : run d E K M) (k : ℕ) (h : k<n) (s : S) (b : L) :
    realizes p (neutral L E) (M k s b) (route (d.record k) (M (k+1) s) b) := by
  obtain ⟨V,a,m⟩ := v.2.2 k h (d.input (k+1) s) b
  exact ⟨V,a,m s rfl⟩

end ClockFlow.Schedule
