import ClockFlow.OrderLabels

/-! The existence of a reversible two-contact realization can be
tested by joint frequencies on a single stationary source, provided
its reference and the target family are calibrated. -/
noncomputable section
namespace ClockFlow.Order
open Matrix Finset Conserving Tag
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I D S T A B : Type*} [Fintype I] [DecidableEq I]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  {K : S → T → A → B → Operator I}
  {C : S → T → A → D → B → Operator I} {E : D → Operator I}
  {p : B} {q : A}
open Answer
variable {X Y R H : Operator I}
variable [Fintype S] [Fintype T] [Nonempty S] [Nonempty T]

def seen (K : S → T → A → B → Operator I) (s : S) (t : T) (a : A) (j : Ref S T A) :=
  chance (gram (K s t a)) (label K j)

def independent (K : S → T → A → B → Operator I) :=
  ∀ s a t t' j, seen K s t a j=seen K s t' a j

omit [DecidableEq A] [DecidableEq B] [Fintype A] [Nonempty S] [Nonempty T] in
theorem seen_scale (K : S → T → A → B → Operator I) (s : S) (t : T) (a : A)
    (j : Ref S T A) :
    seen K s t a j=refScale S T * chance (gram (K s t a)) (gram (K j.1.1 j.1.2 j.2)) := by
  rw [seen,chance,chance,witness,witness,label,dot_scale,mul_left_comm]

omit [DecidableEq A] [DecidableEq B] [Fintype A] in
theorem observable [Nonempty I] : independent K ↔ blind K := by
  constructor
  · intro m s a t r
    have x (j : Ref S T A) := m s a t r j
    simp_rw [seen_scale,mul_right_inj' (scale_pos S T).ne'] at x
    exact (probe_iff (nonneg_iff_posSemidef.mp (gram_pos _)).1
      (nonneg_iff_posSemidef.mp (gram_pos _)).1).mp ⟨x ((s,t),a),x ((s,r),a)⟩
  intro w s a t r j
  rw [seen,seen,w s a t r]

theorem operational [Nonempty I] (q : A) (k : full K) (h : ∀ i, (E i).IsHermitian)
    (c : ∀ s t a i b, (C s t a i b).IsHermitian)
    (z : ∀ s t a i, C s t a i p=E i)
    (e : ∀ s t a, preserves E (C s t a) (K s t a)) :
    circuit q p E C K ↔ independent K := by
  rw [circuit_test q k h c z e,observable]

end ClockFlow.Order
