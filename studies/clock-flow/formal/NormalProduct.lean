import ClockFlow.IntertwineHeat

/-! Normality of a product of two self-adjoint heat kernels suffices.
No invertibility, finite dimension or bound on their logarithms. -/
noncomputable section
namespace ClockFlow.Heat
open NormedSpace
variable {R : Type*} [NormedRing R] [StarRing R] [CStarRing R]
    [NormedAlgebra ℂ R] [StarModule ℂ R] [CompleteSpace R] {A B T X : R}

theorem adjoint_slide (h : Commute (star T) T) (m : T*A = A*star T) :
    star T*A = A*T := by
  have j (z : ℂ) := ((hasDerivAt_exp_smul_const (star T) z).mul_const A).mul
    (hasDerivAt_exp_smul_const (-T) z)
  have d : Differentiable ℂ (test T A) := fun z => (j z).differentiableAt
  have b : Bornology.IsBounded (Set.range (test T A)) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨‖A‖,?_⟩
    rintro _ ⟨z,rfl⟩
    exact (fixed_norm h m z).le
  have k : test T A = fun _ => test T A 0 :=
    funext fun z => d.apply_eq_apply_of_bounded b z 0
  have p : HasDerivAt (test T A) 0 0 := k.symm ▸ hasDerivAt_const 0 (test T A 0)
  have q := (j 0).unique p
  simpa [sub_eq_zero,← sub_eq_add_neg] using q

theorem squares (a : star A = A) (b : star B = B) (h : Commute (star (A*B)) (A*B)) :
    Commute (A*A) B := by
  have m := adjoint_slide h (A := A) (by rw [star_mul,a,b,mul_assoc])
  rw [star_mul,a,b,mul_assoc,← mul_assoc A A B] at m
  exact m.symm

theorem product (a : star A = A) (b : star B = B) (e : X*star X = 1)
    (m : A*B=B*A*X) : Commute (A*A) (B*B) := by
  have q : Commute (star (A*B)) (A*B) := by
    have f := congrArg (fun t => t*star t) m
    dsimp only at f
    rw [star_mul (B*A),← mul_assoc,mul_assoc (B*A) X,e,mul_one,star_mul,
      star_mul,a,b] at f
    rw [star_mul,a,b]
    exact f.symm
  exact (squares a b q).mul_right (squares a b q)

end ClockFlow.Heat
