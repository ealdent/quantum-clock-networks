import ClockFlow.RelativeLeak

/-! Restrict any instrument passing the mixed-state test. Branch
probabilities, conditional states and multiplication all agree. -/
noncomputable section
namespace ClockFlow.RelativeCode
open Matrix Finset Meter Flux GroundRelation
open scoped ComplexOrder ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {T : Matrix J I ℂ} {A B : Obs I} {P Q : Obs J}

omit [DecidableEq J] in
theorem norm_column (h : Tᴴ*T=1) (a : respects T P) :
    pull T (Pᴴ*P) = (pull T P)ᴴ * pull T P := by
  calc
    _ = (P*T)ᴴ*(P*T) := by simp only [pull,conjTranspose_mul,Matrix.mul_assoc]
    _ = _ := by
      rw [show P*T=T*pull T P from a,conjTranspose_mul,Matrix.mul_assoc,
        ← Matrix.mul_assoc Tᴴ,h,Matrix.one_mul]

omit [DecidableEq I] [DecidableEq J] in
theorem map_product (a : respects T Q) (P : Obs J) :
    pull T (P*Q) = pull T P * pull T Q := by
  rw [pull,Matrix.mul_assoc,Matrix.mul_assoc,show Q*T=T*pull T Q from a]
  simp only [pull,Matrix.mul_assoc]

omit [DecidableEq I] [DecidableEq J] in
theorem composed (a : respects T P) (b : respects T Q) : respects T (P*Q) := by
  unfold respects
  rw [map_product b,Matrix.mul_assoc,show Q*T=T*pull T Q from b,← Matrix.mul_assoc,
    show P*T=T*pull T P from a,Matrix.mul_assoc]

variable {L : Type*} [Fintype L] {V : L → Obs J}

theorem complete_pull (h : Tᴴ*T=1) (v : Complete V) (s : ∀ l, respects T (V l)) :
    Complete (fun l => pull T (V l)) := by
  unfold Complete
  calc
    _ = ∑ l, pull T ((V l)ᴴ * V l) := sum_congr rfl fun l _ => (norm_column h (s l)).symm
    _ = 1 := by
      unfold pull
      rw [← Matrix.sum_mul,← Matrix.mul_sum,v,Matrix.mul_one,h]

theorem restrict_family (h : Tᴴ*T=1) (v : Complete V)
    (k : avg (∑ l, V l * side T * (V l)ᴴ) (outside T)=0) :
    ∃ K : L → Obs I, Complete K ∧ ∀ l M,
      V l * onlySide T M * (V l)ᴴ = onlySide T (K l*M*(K l)ᴴ) ∧
      trace (V l * onlySide T M * (V l)ᴴ) = trace (K l*M*(K l)ᴴ) := by
  have a := (one_test h V).mp k
  refine ⟨_,complete_pull h v a,fun l M => ⟨action (a l) M,?_⟩⟩
  rw [action (a l),trace_eq h]

end ClockFlow.RelativeCode
