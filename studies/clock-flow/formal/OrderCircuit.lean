import ClockFlow.OrderPair

/-! Both contacts can be realized by conserving unitaries. The second
may depend on the two choices and on the first record. -/
noncomputable section
namespace ClockFlow.Order
open Matrix Finset Conserving Tag
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I D S T A B : Type*} [Fintype I] [DecidableEq I]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  {K : S → T → A → B → Operator I}
  {C : S → T → A → D → B → Operator I} {E : D → Operator I}
  {p : B} {q : A}

def neutral (A : Type*) (E : D → Operator I) (i : D) (_ : A) := E i

def circuit (q : A) (p : B) (E : D → Operator I) (C : S → T → A → D → B → Operator I)
    (K : S → T → A → B → Operator I) :=
  ∃ V : S → Operator (I × A), (∀ s, legal (neutral A E) (V s)) ∧
    ∃ W : S → T → A → Operator (I × B), (∀ s t a, legal (C s t a) (W s t a)) ∧
    ∀ s t a b, branches p (W s t a) b * branches q (V s) a=K s t a b

theorem circuit.ordered (m : circuit q p E C K) : ordered p E C K := by
  obtain ⟨V,v,W,w,t⟩ := m
  refine ⟨fun s => branches q (V s),fun s => built_complete q (v s).1,?_,
    fun s r a => ⟨_,w s r a,t s r a⟩⟩
  intro s a i
  exact (built_preserves (E:=E) (p:=q) (fun _ => rfl) (v s) i a).symm

theorem ordered.circuit (m : ordered p E C K) (h : ∀ i, (E i).IsHermitian)
    (q : A) : circuit q p E C K := by
  obtain ⟨M,n,y,r⟩ := m
  have a (s : S) : preserves E (neutral A E) (M s) := fun i l => (y s l i).symm.eq
  choose V v t using fun s => fresh (p:=q) (fun _ => rfl) h (fun i _ => h i) (a s) (n s)
  unfold realizes at r
  choose W w u using r
  refine ⟨V,v,W,w,fun s r a b => ?_⟩
  rw [t]
  exact u _ _ _ _

theorem circuit_test [Nonempty T] (q : A) (k : full K) (h : ∀ i, (E i).IsHermitian)
    (c : ∀ s t a i b, (C s t a i b).IsHermitian)
    (z : ∀ s t a i, C s t a i p=E i)
    (e : ∀ s t a, preserves E (C s t a) (K s t a)) :
    circuit q p E C K ↔ blind K := by
  rw [← pair_test k h c z e]
  exact ⟨circuit.ordered,fun m => m.circuit h _⟩

end ClockFlow.Order
