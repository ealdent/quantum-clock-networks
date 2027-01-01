import ClockFlow.OrderVisible

/-! With neutral record labels, interchanging the two contacts uses
the same conservation laws. The two independent tests can both pass. -/
noncomputable section
namespace ClockFlow.Order
open Matrix Finset Conserving Tag
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I D S T A B : Type*} [Fintype I] [DecidableEq I]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  {K : S → T → A → B → Operator I}
  {C : S → T → A → D → B → Operator I} {E : D → Operator I}
  {p : B} {q : A}

def swapped (K : S → T → A → B → Operator I) (t : T) (s : S) (b : B) (a : A) :=
  K s t a b

def conserving (E : D → Operator I) (K : S → T → A → B → Operator I) :=
  ∀ s t a b i, Commute (K s t a b) (E i)

def possible (q : A) (p : B) (E : D → Operator I) (K : S → T → A → B → Operator I) :=
  circuit q p E (fun _ _ _ => neutral B E) K

omit [DecidableEq A] [DecidableEq B] in
theorem swapped_full (k : full K) : full (swapped K) := by
  intro t s
  have m := k s t
  unfold complete at m ⊢
  rw [Fintype.sum_prod_type,sum_comm] at m
  rw [Fintype.sum_prod_type]
  exact m

omit [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B] [DecidableEq I] in
theorem swapped_conserving (e : conserving E K) : conserving E (swapped K) :=
  fun t s b a i => e s t a b i

theorem candidate [Nonempty T] (k : full K) (h : ∀ i, (E i).IsHermitian)
    (e : conserving E K) (q : A) (p : B) :
    possible q p E K ↔ blind K :=
  circuit_test q k h (fun _ _ _ i _ => h i) (fun _ _ _ _ => rfl)
    (fun s t a i b => (e s t a b i).symm.eq)

theorem either [Nonempty S] [Nonempty T] (k : full K) (h : ∀ i, (E i).IsHermitian)
    (e : conserving E K) (q : A) (p : B) :
    (possible q p E K ∧ possible p q E (swapped K)) ↔
    blind K ∧ blind (swapped K) := by
  rw [candidate k h e,candidate (swapped_full k) h (swapped_conserving e)]

theorem passive [Nonempty S] [Subsingleton S] [Nonempty T] [Subsingleton T]
    (k : full K) (h : ∀ i, (E i).IsHermitian) (e : conserving E K) (q : A) (p : B) :
    possible q p E K ∧ possible p q E (swapped K) := by
  apply (either k h e q p).mpr
  constructor <;> intro s a t t' <;> rw [Subsingleton.elim t t']

end ClockFlow.Order
