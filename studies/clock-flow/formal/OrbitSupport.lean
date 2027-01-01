import ClockFlow.OrbitExchange

/-! The least candidate projection containing all marked columns.
Testing whether a linear matrix in the algebra kills the inputs suffices. -/
noncomputable section
namespace ClockFlow.Conserving
open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {U V A B X Y Q : Operator I} {K L : Type*} {D : K → Operator I} {H : L → Operator I}
variable {S T : Set (Operator I)} {E F W R : Operator I}
open scoped ComplexOrder
variable {J : Type*} [Fintype J] [DecidableEq J] {M N : Matrix I J ℂ}

def covered (S : Set (Operator I)) (M : Matrix I J ℂ) (P : Operator I) :=
  P ∈ central S ∧ IsStarProjection P ∧ P*M=M ∧
    ∀ Z ∈ central S, Z*M=0 → Z*P=0

def determines (S : Set (Operator I)) (M : Matrix I J ℂ) :=
  ∀ Z ∈ central S, Z*M=0 → Z=0

omit [DecidableEq J] in
theorem cover_exists (s : selfClosed S) (M : Matrix I J ℂ) :
    ∃ P, covered S M P := by
  classical
  let c := Module.finBasis ℂ (central (central S : Set (Operator I)))
  have g : equalTests (central S) M M := fun _ _ => rfl
  refine ⟨_,fit_here s c g,fit_projection _,send_original c (fit_sends rfl),?_⟩
  intro Z a k
  have m : Z*expanded c M=0 := by
    rw [← expanded_zero (J:=J) c,send_expanded]
    intro B b
    rw [← Matrix.mul_assoc,← (central_iff.mp b _ a).eq,Matrix.mul_assoc,k,Matrix.mul_zero]
  rw [fit,← Matrix.mul_assoc,← Matrix.mul_assoc,m,Matrix.zero_mul,Matrix.zero_mul]

omit [DecidableEq J] [Fintype J] in
theorem covered.fixes (h : covered S M Q) (a : U ∈ central S) (k : U*M=M) : U*Q=Q := by
  have d := h.2.2.2 _ ((central S).sub_mem a (central_one S))
    (by rw [Matrix.sub_mul,k,Matrix.one_mul,sub_self])
  rwa [Matrix.sub_mul,Matrix.one_mul,sub_eq_zero] at d

omit [DecidableEq J] [Fintype J] in
theorem covered.criterion (h : covered S M Q) : determines S M ↔ Q=1 := by
  constructor
  · intro t
    apply sub_eq_zero.mp
    exact t _ ((central S).sub_mem h.1 (central_one S))
      (by rw [Matrix.sub_mul,h.2.2.1,Matrix.one_mul,sub_self])
  intro k Z a m
  simpa only [k,Matrix.mul_one] using h.2.2.2 Z a m

omit [DecidableEq J] [Fintype J] in
theorem determines.eq (t : determines S M) (a : U ∈ central S) (b : V ∈ central S)
    (h : U*M=V*M) : U=V :=
  sub_eq_zero.mp (t _ ((central S).sub_mem a b) (by rw [Matrix.sub_mul,h,sub_self]))

end ClockFlow.Conserving
