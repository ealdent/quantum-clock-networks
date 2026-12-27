import ClockFlow.OrderCoherent

/-! Exact equality of coherent maps in a common register layout.
The comparison includes every input and every joint output test. -/
noncomputable section
namespace ClockFlow.Order
open Matrix Finset Conserving Tag
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I D S T A B : Type*} [Fintype I] [DecidableEq I]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  {K : S → T → A → B → Operator I}
  {C : S → T → A → D → B → Operator I} {E : D → Operator I}
  {p : B} {q : A}
variable {V : Operator (I × A)} {W : A → Operator (I × B)}

def writing (q : A) (p : B) (V : Operator (I × A)) (W : A → Operator (I × B)) :
    Matrix (I × (A × B)) I ℂ :=
  Matrix.of fun x j => coherent q p V W ((x.1,x.2.2),x.2.1) j

def exchange (X : Matrix (I × (B × A)) I ℂ) : Matrix (I × (A × B)) I ℂ :=
  Matrix.of fun x j => X (x.1,x.2.2,x.2.1) j

def output (K : S → T → A → B → Operator I) (s : S) (t : T) :=
  stack (Function.uncurry (K s t))

omit [DecidableEq I] [Fintype I] [DecidableEq A] [Fintype A] [DecidableEq B] [Fintype B] in
theorem relayout (K : S → T → A → B → Operator I) (s : S) (t : T) :
    exchange (output (swapped K) t s)=output K s t := rfl

theorem circuit.build (m : circuit q p E C K) :
    ∃ V : S → Operator (I × A), (∀ s, legal (neutral A E) (V s)) ∧
    ∃ W : S → T → A → Operator (I × B), (∀ s t a, legal (C s t a) (W s t a)) ∧
    ∀ s t, writing q p (V s) (W s t)=output K s t := by
  obtain ⟨V,v,W,w,d⟩ := m
  refine ⟨V,v,W,w,fun s t => ?_⟩
  ext ⟨i,a,b⟩ j : 1
  rw [writing,of_apply,coherent_row,d]
  rfl

theorem two_orders (f : possible q p E K) (r : possible p q E (swapped K)) :
    ∃ (V : S → Operator (I × A)) (W : S → T → A → Operator (I × B))
      (V' : T → Operator (I × B)) (W' : T → S → B → Operator (I × A)),
    (∀ s, legal (neutral A E) (V s)) ∧ (∀ s t a, legal (neutral B E) (W s t a)) ∧
    (∀ t, legal (neutral B E) (V' t)) ∧ (∀ t s b, legal (neutral A E) (W' t s b)) ∧
    ∀ s t, writing q p (V s) (W s t) = exchange (writing p q (V' t) (W' t s)) ∧
      writing q p (V s) (W s t)=output K s t := by
  obtain ⟨V,v,W,w,d⟩ := circuit.build f
  obtain ⟨V',v',W',w',d'⟩ := circuit.build r
  exact ⟨V,W,V',W',v,w,v',w',fun s t =>
    ⟨(d s t).trans ((congrArg exchange (d' t s)).trans (relayout K s t)).symm,d s t⟩⟩

end ClockFlow.Order
