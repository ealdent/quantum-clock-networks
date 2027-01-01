import ClockFlow.RepeatShift
import ClockFlow.RepeatTrace

/-! Indistinguishability includes every cross term at equal use count.
Hence it survives an untouched reference memory assembled from such indices. -/
noncomputable section
namespace ClockFlow.Repeat
open Matrix Finset Conserving Tag Answer
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I D : Type*} [Fintype I] [DecidableEq I] {H : D → Operator I}
  {U V X Y R Z A B P Q : Operator I}

variable {n m : ℕ} {f g : Expression I}

omit [DecidableEq I] in
theorem right_switch (r : R.IsHermitian) (w : A*R=B*R) : R*Aᴴ=R*Bᴴ := by
  simpa only [conjTranspose_mul,r.eq] using congrArg Matrix.conjTranspose w

theorem combine (r : R.IsHermitian) (a : A*R=X*Z*R) (b : B*R=Y*Z*R)
    (z : Z ∈ unitary (Operator I)) (c : Commute Z R) :
    A*R*Bᴴ=X*R*Yᴴ := by
  have m := (fixed z).mpr c
  unfold channel at m
  rw [a,Matrix.mul_assoc,right_switch r b,conjTranspose_mul]
  simp only [Matrix.mul_assoc] at m ⊢
  rw [← Matrix.mul_assoc R Zᴴ,← Matrix.mul_assoc Z (R*Zᴴ),m]

theorem uses.cross (a : uses H n f) (b : uses H n g) (u : allowed H U) (v : allowed H V)
    (r : R.IsHermitian) (w : R ∈ symmetries H) (h : hidden H R (Vᴴ*U)) :
    f U*R*(g U)ᴴ=f V*R*(g V)ᴴ :=
  combine r (a.move u v h) (b.move u v h) (pow_mem (v.adj.mul u).1 _)
    ((h.fixed_state (v.adj.mul u).1 w r).pow_left n)

def identical (H : D → Operator I) (R U V : Operator I) :=
  ∀ (n : ℕ) (f g : Expression I), uses H n f → uses H n g →
    f U*R*(g U)ᴴ=f V*R*(g V)ᴴ

theorem hidden.every_protocol (u : allowed H U) (v : allowed H V) (r : R.IsHermitian)
    (w : R ∈ symmetries H) (h : hidden H R (Vᴴ*U)) : identical H R U V :=
  fun _ _ _ a b => a.cross b u v r w h

end ClockFlow.Repeat
