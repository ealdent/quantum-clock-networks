import Formal.ClockBinaryStatesLottery

/-!
Born linearity identifies the Bayes risk of the two matrices
with the error of the full exam. This is an equality for every
reader and every lottery, before taking any infimum.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BinaryStates
open Readout Resonance Register Offset Apparatus Grouped

open Challenge Storage
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
variable {H P : Operator X} {n : ℕ}
variable (L : Fin n → Link H P)

def error (A : Plan H I) := risk (prior L) (pooled L) (reply A)

theorem label_risk (A : Plan H I) (b : Bool) (p : 0 < prior L b) :
    prior L b * (if b then 1 - reply A (pooled L b) else reply A (pooled L b)) =
      ∑ t, allocation L b t * A.wrong (vector L t) b := by
  rw [lottery]
  have e : (if b then 1 - ∑ t, given L b t * A.yes (vector L t)
      else ∑ t, given L b t * A.yes (vector L t)) =
      ∑ t, given L b t * A.wrong (vector L t) b := by
    cases b
    · rfl
    simp only [Plan.wrong,if_true,mul_sub,mul_one,sum_sub_distrib,normalized L p]
  rw [e,mul_sum]
  exact sum_congr rfl fun t _ => by rw [← mul_assoc,bayes L p]

theorem identical (p : ∀ b, 0 < prior L b) (A : Plan H I) :
    error L A = A.error L := by
  have a := label_risk L A false (p false)
  have c := label_risk L A true (p true)
  simp only [if_true,Bool.false_eq_true,if_false] at a c
  rw [error,risk,a,c,← sum_add_distrib,← A.scored]
  apply sum_congr rfl
  rintro ⟨i,t,b⟩ _
  cases b <;> simp [allocation]

theorem single (p : ∀ b, 0 < prior L b) (D : Reader H Y) :
    risk (prior L) (pooled L) (probability (induced D)) = D.error L := by
  rw [← D.single L,← identical L p,error]
  simp only [risk,standalone]

end ClockNetwork.BinaryStates
