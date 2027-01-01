import ClockFlow.OrderFactor

/-! A table indexed by two independent choices and their two
records. The algebraic test on the table mentions no order of contact. -/
noncomputable section
namespace ClockFlow.Order
open Matrix Finset Conserving Tag
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I D S T A B : Type*} [Fintype I] [DecidableEq I]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  {K : S → T → A → B → Operator I}
  {C : S → T → A → D → B → Operator I} {E : D → Operator I}
  {p : B} {q : A}

def full (K : S → T → A → B → Operator I) :=
  ∀ s t, complete (Function.uncurry (K s t))

def blind (K : S → T → A → B → Operator I) :=
  ∀ s a t t', gram (K s t a)=gram (K s t' a)

def ordered (p : B) (E : D → Operator I) (C : S → T → A → D → B → Operator I)
    (K : S → T → A → B → Operator I) :=
  ∃ M : S → A → Operator I, (∀ s, complete (M s)) ∧
    (∀ s a i, Commute (M s a) (E i)) ∧
    ∀ s t a, realizes p (C s t a) (M s a) (K s t a)

def root (K : S → T → A → B → Operator I) (t : T) (s : S) (a : A) :=
  CFC.sqrt (gram (K s t a))

omit [DecidableEq A] [DecidableEq B] in
theorem root_complete (k : full K) (t : T) (s : S) : complete (root K t s) := by
  have m := k s t
  simp only [complete,Fintype.sum_prod_type,Function.uncurry_apply_pair] at m
  unfold complete root
  simp_rw [root_square]
  exact m

omit [DecidableEq A] in
theorem ordered.blind (m : ordered p E C K) : blind K := by
  obtain ⟨_,_,_,r⟩ := m
  exact fun s a t t' => (r s t a).gram_eq.trans (r s t' a).gram_eq.symm

omit [DecidableEq A] in
theorem pair_test [Nonempty T] (k : full K) (h : ∀ i, (E i).IsHermitian)
    (c : ∀ s t a i b, (C s t a i b).IsHermitian)
    (z : ∀ s t a i, C s t a i p=E i)
    (e : ∀ s t a, preserves E (C s t a) (K s t a)) :
    ordered p E C K ↔ blind K := by
  refine ⟨ordered.blind,fun w => ?_⟩
  obtain ⟨r⟩ := (inferInstance : Nonempty T)
  have m (s : S) (a : A) := root_commutes (e s r a) h (c s r a)
  refine ⟨_,root_complete k r,m,fun s t a => ?_⟩
  apply (factor (z s t a) h (c s t a) (e s t a) (m s a)).mpr
  rw [root_square]
  exact w s a t r

end ClockFlow.Order
