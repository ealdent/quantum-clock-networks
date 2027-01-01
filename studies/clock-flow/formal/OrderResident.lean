import ClockFlow.OrderStatic

/-! The conditional independence test as an equation among weights in
a single stationary state. Every setting must have positive probability. -/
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
variable [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]
  {v : S × T → ℂ}

def conditional (v : S × T → ℂ) (K : S → T → A → B → Operator I)
    (s : S) (t : T) (a : A) (j : Ref S T A) :=
  (∑ b, entry v K s t a b (label K j)) / ∑ a, ∑ b, entry v K s t a b 1

theorem conditioned [Nonempty I] (k : full K) (u : ∀ d, v d≠0)
    (s : S) (t : T) (a : A) (j : Ref S T A) :
    conditional v K s t a j=seen K s t a j := by
  rw [conditional,read_test,settings_seen k,mul_div_cancel_left₀ _ (by
    rw [ne_eq,Complex.normSq_eq_zero]; exact u _)]

theorem resident [Nonempty I] [Nonempty S] [Nonempty T]
    (q : A) (k : full K) (u : ∀ d, v d≠0) (h : ∀ i, (E i).IsHermitian)
    (c : ∀ s t a i b, (C s t a i b).IsHermitian)
    (z : ∀ s t a i, C s t a i p=E i)
    (e : ∀ s t a, preserves E (C s t a) (K s t a)) :
    circuit q p E C K ↔ ∀ s a t t' j,
      conditional v K s t a j=conditional v K s t' a j := by
  simp only [conditioned k u]
  exact operational q k h c z e

theorem internal_tests (h : ∀ i, (E i).IsHermitian)
    (c : ∀ s t a i b, (C s t a i b).IsHermitian)
    (e : ∀ s t a, preserves E (C s t a) (K s t a))
    (i : D) (j : Index S T A B) (r : Ref S T A) :
    Commute (balance (blockDiagonal (cost C i)) (E i)) (flag I j ⊗ₖ (label K r)ᵀ) :=
  preserve_charge (readable _ _).symm (((e _ _ _).total h (c _ _ _) i).symm.smul_right _)

end ClockFlow.Order
