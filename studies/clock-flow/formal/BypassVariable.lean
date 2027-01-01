import ClockFlow.RepeatOperational

/-! Coherent control of whether an operation occurs is a different
oracle. Allow sums of amplitudes with unequal numbers of uses. -/
noncomputable section
namespace ClockFlow.Repeat
open Matrix Finset Conserving Tag Answer
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I D : Type*} [Fintype I] [DecidableEq I] {H : D → Operator I}
  {U V X Y R Z A B P Q : Operator I}

def anyCount (H : D → Operator I) (f : Expression I) :=
  ∃ (n : ℕ) (F : Fin n → Expression I), (∀ i, ∃ k, uses H k (F i)) ∧
    ∀ X, f X=∑ i, F i X

def equalOnSource (H : D → Operator I) (R U V : Operator I) :=
  ∀ A ∈ symmetries H, U*A*R=V*A*R

theorem slot_equivalence (v : allowed H V) :
    equalOnSource H R U V ↔ hidden H R (Vᴴ*U) ∧ U*R=V*R := by
  constructor
  · intro h
    have e : U*R=V*R := by simpa only [Matrix.mul_one] using h 1 (here_one H)
    refine ⟨fun A a => test_iff.mpr ?_,e⟩
    have y : Vᴴ*U*R=R := by
      rw [Matrix.mul_assoc,e,← Matrix.mul_assoc,before v.1,Matrix.one_mul]
    rw [Matrix.mul_assoc _ (Vᴴ*U),y,Matrix.mul_assoc Vᴴ U,Matrix.mul_assoc Vᴴ,h _ a,
      ← Matrix.mul_assoc,← Matrix.mul_assoc,before v.1,Matrix.one_mul]
  rintro ⟨h,e⟩ B b
  have y : Vᴴ*U*R=R := by
    rw [Matrix.mul_assoc,e,← Matrix.mul_assoc,before v.1,Matrix.one_mul]
  have g := h.replace_one b V
  rw [as_product v.1,Matrix.mul_assoc _ (Vᴴ*U),y] at g
  exact g

variable {f g : Expression I} {m n : ℕ}

theorem uses.on_source (a : uses H n f) (v : allowed H V)
    (h : equalOnSource H R U V) (b : B ∈ symmetries H) : f U*B*R=f V*B*R := by
  induction a generalizing B with
  | part => rfl
  | box => exact h B b
  | @together _ _ F G _ k l r =>
    have y := congrArg (F U * ·) (r b)
    have z := l (here_mul (k.here (allowed_iff.mp v).2) b)
    simp only [Matrix.mul_assoc] at y z ⊢
    exact y.trans z
  | sum _ _ l r => simp only [Matrix.add_mul,l b,r b]

theorem anyCount.on_source (a : anyCount H f) (v : allowed H V)
    (h : equalOnSource H R U V) : f U*R=f V*R := by
  obtain ⟨n,F,q,k⟩ := a
  rw [k,k,Matrix.sum_mul,Matrix.sum_mul]
  apply sum_congr rfl
  intro i _
  obtain ⟨_,m⟩ := q i
  simpa only [Matrix.mul_one] using m.on_source v h (here_one H)

end ClockFlow.Repeat
