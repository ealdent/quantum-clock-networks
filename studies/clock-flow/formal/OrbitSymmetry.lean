import ClockFlow.OrbitExpand

/-! The fitted isometry automatically respects every required test
because both lists have been extended by the entire commutant. -/
noncomputable section
namespace ClockFlow.Conserving
open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {U V A B X Y Q : Operator I} {K L : Type*} {D : K → Operator I} {H : L → Operator I}
variable {S T : Set (Operator I)} {E F W R : Operator I}
open scoped ComplexOrder
variable {J : Type*} [Fintype J] [DecidableEq J] {M N : Matrix I J ℂ}
variable {Z : Type*} [Fintype Z] (b : Module.Basis Z ℂ (central T))

omit [Fintype Z] [Fintype J] [DecidableEq J] in
theorem expanded_zero : expanded b (0 : Matrix I J ℂ) = 0 := by
  ext i j : 1
  simp [expanded]

omit [Fintype J] [DecidableEq J] in
theorem commute_expanded (a : A ∈ central T) (h : V*expanded b M=expanded b N) :
    (V*A-A*V)*expanded b M=0 := by
  rw [← expanded_zero (J:=J) b,send_expanded]
  intro B p
  have k := (send_expanded b).mp h
  rw [Matrix.sub_mul,Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc A B,k _ (central_mul a p),
    k B p,Matrix.mul_assoc,sub_self,Matrix.mul_zero]

omit [Fintype J] [DecidableEq J] in
theorem send_original (h : V*expanded b M=expanded b N) : V*M=N := by
  simpa only [Matrix.one_mul] using (send_expanded b).mp h _ (central_one T)

theorem into_double (a : A ∈ S) : A ∈ central (central S : Set (Operator I)) :=
  fun _ h => (central_iff.mp h _ a).symm

variable [DecidableEq Z]
theorem fit_here (s : selfClosed S)
    (c : Module.Basis Z ℂ (central (central S : Set (Operator I))))
    (h : equalTests (central S) M N) :
    fit (expanded c M) (expanded c N) ∈ central S := by
  intro A a
  have g := expanded_gram c s.central h
  exact fit_commutes g (commute_expanded c (into_double a) (fit_sends g))
    (commute_expanded c (into_double (s _ a)) (fit_sends g.symm))

end ClockFlow.Conserving
