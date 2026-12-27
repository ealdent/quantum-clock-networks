import ClockFlow.RepeatExpression

/-! The relative operation moves to the far end of every word of
the same degree, even on a singular source. -/
noncomputable section
namespace ClockFlow.Repeat
open Matrix Finset Conserving Tag Answer
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I D : Type*} [Fintype I] [DecidableEq I] {H : D → Operator I}
  {U V X Y R Z A B P Q : Operator I}

variable {n m : ℕ} {f g : Expression I}

theorem here_pow (a : A ∈ symmetries H) (n : ℕ) : A^n ∈ symmetries H :=
  fun Q q => (central_iff.mp a Q q).pow_left n

theorem as_product (v : V ∈ unitary (Operator I)) (U : Operator I) :
    V*(Vᴴ*U)=U := by
  rw [← Matrix.mul_assoc,after v,Matrix.one_mul]

theorem hidden.replace_one (h : hidden H R Z) (x : X ∈ symmetries H) (V : Operator I) :
    V*Z*X*R=V*X*Z*R := by
  simpa only [Matrix.mul_assoc] using congrArg (V * ·) (test_iff.mp (h x))

theorem uses.move_right (a : uses H n f) (v : allowed H V) (z : allowed H Z)
    (h : hidden H R Z) (b : B ∈ symmetries H) :
    f (V*Z)*B*R=f V*B*Z^n*R := by
  induction a generalizing B with
  | part k => rw [pow_zero,Matrix.mul_one]
  | box => rw [pow_one]; exact h.replace_one b V
  | @together i j F G s t l r =>
    have e := congrArg (F (V*Z) * ·) (r b)
    have k := l (here_mul (here_mul (t.here (allowed_iff.mp v).2) b)
      (here_pow (allowed_iff.mp z).2 j))
    rw [Nat.add_comm i j,pow_add]
    simpa only [Matrix.mul_assoc] using e.trans
      (by simpa only [Matrix.mul_assoc] using k)
  | sum _ _ l r =>
    simp only [Matrix.add_mul,l b,r b]

theorem uses.move (a : uses H n f) (u : allowed H U) (v : allowed H V)
    (h : hidden H R (Vᴴ*U)) :
    f U*R=f V*(Vᴴ*U)^n*R := by
  simpa only [as_product v.1,Matrix.mul_one] using
    a.move_right v (v.adj.mul u) h (here_one H)

end ClockFlow.Repeat
