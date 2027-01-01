import ClockFlow.OrderProgram

/-! The same stationary state gives all joint frequencies. The
setting and the untouched reference have exactly product statistics. -/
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

def entry (v : S × T → ℂ) (K : S → T → A → B → Operator I) (s : S) (t : T)
    (a : A) (b : B) (R : Operator I) :=
  dot (state (stack (program v K) * bell I)) (flag I ((s,t),(a,b)) ⊗ₖ Rᵀ)

theorem read_entry (v : S × T → ℂ) (K : S → T → A → B → Operator I) (s : S) (t : T)
    (a : A) (b : B) (R : Operator I) :
    entry v K s t a b R =
      Complex.normSq (v (s,t)) * chance ((K s t a b)ᴴ*K s t a b) R := by
  rw [entry,branch_test,program,prob_scale,chance,chance,witness,witness,
    dot_symm R,dot_scale,dot_symm _ R,mul_left_comm]

theorem read_test (v : S × T → ℂ) (K : S → T → A → B → Operator I)
    (s : S) (t : T) (a : A) (j : Ref S T A) :
    ∑ b, entry v K s t a b (label K j) = Complex.normSq (v (s,t)) * seen K s t a j := by
  simp_rw [read_entry]
  rw [← mul_sum,chance_sum,seen]

theorem setting (k : full K) (v : S × T → ℂ) (s : S) (t : T) (R : Operator I) :
    ∑ a, ∑ b, entry v K s t a b R =
      Complex.normSq (v (s,t)) * ((Fintype.card I:ℝ)⁻¹ * (trace R).re) := by
  simp_rw [read_entry,← mul_sum]
  have m := chance_sum (Function.uncurry (K s t)) R
  rw [Fintype.sum_prod_type,show gram (Function.uncurry (K s t))=1 from k s t] at m
  rw [show (∑ a, ∑ b, chance ((K s t a b)ᴴ*K s t a b) R) = chance 1 R from m,
    chance,witness,dot,Matrix.mul_one]

theorem settings_seen [Nonempty I] (k : full K) (v : S × T → ℂ) (s : S) (t : T) :
    ∑ a, ∑ b, entry v K s t a b 1=Complex.normSq (v (s,t)) := by
  rw [setting k,trace_one,Complex.natCast_re,inv_mul_cancel₀ (by positivity),mul_one]

end ClockFlow.Order
