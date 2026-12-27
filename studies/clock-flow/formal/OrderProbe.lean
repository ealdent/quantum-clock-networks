import ClockFlow.OrderCircuit

/-! A fixed maximally entangled source reads the matrix condition.
To compare two positive effects it suffices to test the two effects
themselves on the reference. -/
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

omit [DecidableEq I] in
theorem self_pair (x : X.IsHermitian) (y : Y.IsHermitian) :
    weight (X-Y)=(dot X X-dot X Y)-(dot Y X-dot Y Y) := by
  rw [← dot_self (x.sub y),dot_sub,dot_symm X (X-Y),dot_symm Y (X-Y),dot_sub,dot_sub,
    dot_symm Y X]

def chance (X R : Operator I) :=
  dot (state (bell I)) (X ⊗ₖ Rᵀ)

theorem signal_size (x : X.IsHermitian) (y : Y.IsHermitian) :
    (chance X X-chance Y X)-(chance X Y-chance Y Y) =
    (Fintype.card I:ℝ)⁻¹ * weight (X-Y) := by
  simp only [chance,witness,← mul_sub,self_pair x y]

theorem probe_iff [Nonempty I] (x : X.IsHermitian) (y : Y.IsHermitian) :
    chance X X=chance Y X ∧ chance X Y=chance Y Y ↔ X=Y := by
  constructor
  · rintro ⟨a,b⟩
    have m := signal_size x y
    rw [a,b,sub_self,sub_self,sub_self,eq_comm,mul_eq_zero,
      or_iff_right (by positivity),weight_zero,sub_eq_zero] at m
    exact m
  rintro rfl
  exact ⟨rfl,rfl⟩

omit [DecidableEq A] [DecidableEq B] in
theorem marginal (k : full K) (s : S) (t : T) :
    parent (fun a => gram (K s t a)) := by
  refine ⟨fun _ => gram_pos _,?_⟩
  have m := k s t
  simp only [complete,Fintype.sum_prod_type,Function.uncurry_apply_pair] at m
  exact m

omit [DecidableEq A] [DecidableEq B] in
theorem effect (k : full K) (s : S) (t : T) (a : A) : gram (K s t a) ∈ Set.Icc 0 1 := by
  have m := marginal k s t
  exact ⟨m.1 a,(single_le_sum (f:=fun a => gram (K s t a)) (fun i _ => m.1 i)
    (mem_univ a)).trans_eq m.2⟩

end ClockFlow.Order
