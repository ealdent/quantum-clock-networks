import ClockFlow.GroundChannel
import ClockFlow.MeterChoi

/-! A single neutral qubit makes the blank test applicable to
any channel, including unitary channels. It is part of the model. -/
noncomputable section
namespace ClockFlow.GroundRelation
open Matrix Finset Meter Flux
open scoped ComplexConjugate
variable {I L : Type*}

def lifted (K : L → Obs I) (p : Bool × L) : Obs (Bool × I) :=
  Matrix.of fun x y => if x.1 = (!p.1) ∧ y.1 = p.1 then K p.2 x.2 y.2 else 0

theorem neutral {e : I → ℝ} {f : L → ℝ} {K : L → Obs I} (h : Simple e f K) :
    Simple (fun x => e x.2) (fun p => f p.2) (lifted K) := by
  intro p x y n
  apply h p.2 x.2 y.2
  intro g
  simp [lifted,g] at n

variable [Fintype I]

theorem marked (K : L → Obs I) (p : Bool × L) : trace (lifted K p) = 0 := by
  rcases p with ⟨_|_,l⟩ <;>
    simp [trace,lifted]

variable [Fintype L] [DecidableEq I] {K : L → Obs I}

theorem lifted_complete (h : Complete K) : Complete (lifted K) := by
  ext x y : 1
  rcases x with ⟨a,i⟩
  rcases y with ⟨b,j⟩
  have g := congrArg (fun M : Obs I => M i j) h
  cases a <;> cases b <;>
    simp [Fintype.sum_prod_type,Matrix.sum_apply,Matrix.mul_apply,
      conjTranspose_apply,lifted,one_apply]
  all_goals simpa [Matrix.sum_apply,Matrix.mul_apply,one_apply] using g

variable [Nonempty I]

theorem live (h : Complete K) : ∃ l i j, K l i j ≠ 0 := by
  by_contra! z
  obtain ⟨i⟩ := ‹Nonempty I›
  have v := congrArg (fun M : Obs I => M i i) h
  simp [Matrix.sum_apply,Matrix.mul_apply,z] at v

theorem many (h : Complete K) : Multiple (lifted K) := by
  obtain ⟨l,i,j,t⟩ := live h
  rintro ⟨z,V,k⟩
  have n (b : Bool) :
      K l i j = z (b,l) * V (!b,i) (b,j) := by
    have m := congrArg (fun M : Obs (Bool × I) => M (!b,i) (b,j)) (k (b,l))
    simpa [lifted] using m
  have a : z (false,l) ≠ 0 := fun u => t (by rw [n false,u,zero_mul])
  have b : V (false,i) (true,j) ≠ 0 := fun u => t (by rw [n true]; exact mul_eq_zero_of_right _ u)
  have x := congrArg (fun M : Obs (Bool × I) => M (false,i) (true,j)) (k (false,l))
  have y : z (false,l)*V (false,i) (true,j) = 0 := by simpa [lifted] using x.symm
  exact mul_ne_zero a b y

end ClockFlow.GroundRelation
