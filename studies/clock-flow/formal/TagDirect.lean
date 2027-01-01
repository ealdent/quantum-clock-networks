import ClockFlow.TagPull

/-! One joint question fits the entire family of input states, with no
choice of input-dependent effects. The same charges are respected. -/
noncomputable section
namespace ClockFlow.Tag
open Matrix Finset
open Conserving
open scoped ComplexOrder ComplexConjugate Kronecker
variable {I J L : Type*} [Fintype I] [Fintype J] [Fintype L]
  {M N : Matrix I J ℂ} {A B C X Y U V P F : Operator I}
  {Q G : Operator J} {K : L → Operator I}
variable [DecidableEq I] [DecidableEq J]
open scoped MatrixOrder

def lift (J : Type*) [DecidableEq J] (K : L → Operator I) (l : L) :=
  K l ⊗ₖ (1 : Operator J)

def direct (P : Operator I) (Q : Operator J) (K : L → Operator I) :=
  pull (lift J K) (opposite P Q)

theorem lift_complete (J : Type*) [Fintype J] [DecidableEq J] (k : complete K) :
    complete (lift J K) := by
  unfold complete lift
  simp_rw [conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,Matrix.one_mul]
  have s : (∑ l, ((K l)ᴴ*K l) ⊗ₖ (1:Operator J)) =
      (∑ l, (K l)ᴴ*K l) ⊗ₖ (1:Operator J) := by
    ext i j : 1
    simp only [Matrix.sum_apply,kroneckerMap_apply,sum_mul]
  rw [s,show ∑ l, (K l)ᴴ*K l=1 from k,one_kronecker_one]

theorem direct_effect (p : IsStarProjection P) (q : IsStarProjection Q) (k : complete K) :
    direct P Q K ∈ Set.Icc 0 1 :=
  pull_effect (lift_complete J k) ⟨(sharp p q).nonneg,(sharp p q).le_one⟩

theorem direct_conserves (a : A.IsHermitian) (g : G.IsHermitian)
    (p : Commute A P) (q : Commute G Q) (k : ∀ l, Commute A (K l)) :
    Commute (balance A G) (direct P Q K) := by
  apply pull_commute (balance_herm a g) _ (conserved p q)
  intro l
  simpa only [transpose_one,lift] using preserve_charge (k l) (Commute.one_right G)

theorem direct_born (p : IsStarProjection P) (q : IsStarProjection Q)
    (M : Matrix I J ℂ) (K : L → Operator I) :
    (trace (state M * direct P Q K)).re=report P Q M K := by
  rw [direct,pull_trace,report]
  apply sum_congr rfl
  intro l _
  have t := local_product (K l) 1 M
  rw [transpose_one,Matrix.mul_one] at t
  rw [lift,t,born_gap p q]

end ClockFlow.Tag
