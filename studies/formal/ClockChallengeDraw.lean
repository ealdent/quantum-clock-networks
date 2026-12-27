import Formal.ClockChallengeTickets

/-!
Verify the operational score by summing the probabilities of all
wrong answers. The ticket definition is independent of the reader.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Challenge
open Readout Resonance Register Offset Apparatus Storage

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z]
variable {H P : Operator X}
variable {n k : ℕ}

namespace Reader
variable (D : Reader H Y)
def wrong (u : X → ℂ) (a : Bool) := if a then 1-D.yes u else D.yes u

theorem parts (P : Operator X) (u : X → ℂ) :
    ∑ a, chance P u a * D.wrong (unit (piece P u a)) a = D.loss P u := by
  rw [Fintype.sum_bool]
  simp only [chance,wrong,piece,if_true,Bool.false_eq_true,if_false,
    div_mul_eq_mul_div,add_div,sub_div,mul_sub,mul_one,evaluate,loss,mistakes]

variable (L : Fin n → Link H P)
theorem scored : ∑ t, draw L t * D.wrong (vector L t) t.2.2 = D.error L := by
  have e (j : Fin n) (a : Bool) :
      ∑ q, draw L (j,a,q) * D.wrong (vector L (j,a,q)) q =
        D.loss P (endAt (L j) a)/2/(n:ℝ) := by
    simp only [draw,vector,div_mul_eq_mul_div,← sum_div,parts]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,e,Fintype.sum_bool,endAt,if_true,Bool.false_eq_true,
    if_false,← sum_div,error,uniform,pair]
end Reader

namespace Plan
variable (A : Plan H I)
def wrong (u : X → ℂ) (a : Bool) := if a then 1-A.yes u else A.yes u
def fail (u : X → ℂ) (a : Bool) (i : I) :=
  letI := A.finite i
  (A.reader i).wrong u a
theorem aggregate (u : X → ℂ) (a : Bool) :
    A.wrong u a = ∑ i, A.chance i * A.fail u a i := by
  have e (i : I) : A.fail u a i = if a then 1-A.answer u i else A.answer u i := rfl
  cases a <;> simp [wrong,yes,e,mul_sub,sum_sub_distrib,A.total]

theorem scored (L : Fin n → Link H P) :
    ∑ t, draw L t * A.wrong (vector L t) t.2.2 = A.error L := by
  simp only [aggregate,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← show ∑ t, draw L t * A.fail (vector L t) t.2.2 i = A.err L i by
    letI := A.finite i
    exact (A.reader i).scored L,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
end Plan

end ClockNetwork.Challenge
