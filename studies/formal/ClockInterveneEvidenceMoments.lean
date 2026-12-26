import Formal.ClockInterveneEvidenceVariance
import Formal.ClockInterveneParallel

/-! The variance of a sum of independent finite centered observations. This will be used both for the source and for the observers' decision rule. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Evidence
open scoped Classical
open Internal Filter
variable {A B L X : Type} {m n : ℕ}
variable [Fintype A] [Fintype X] [DecidableEq X]
variable {p : A → ℝ}

theorem factorize (x y : A → ℝ) (i j : X) :
    ∑ v : X → A, x (v i) * y (v j) * joint (fun _ => p) v =
      ∏ k : X, ∑ a, (if k = i then x a else 1) * (if k = j then y a else 1) * p a := by
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun v _ => ?_
  simp only [prod_mul_distrib,joint]
  simp

theorem cross (s : Prob p) (x : A → ℝ) (h : ∑ a, x a * p a = 0)
    (i j : X) : ∑ v : X → A, x (v i) * x (v j) * joint (fun _ => p) v =
      if i = j then (∑ a, x a ^ 2 * p a) else 0 := by
  rw [factorize]
  by_cases k : i = j
  · subst j
    rw [if_pos rfl,prod_eq_single i]
    · simp [sq]
    · intro b _ w
      simp [w,s.total]
    simp
  rw [if_neg k]
  exact prod_eq_zero (mem_univ i) (by simp [k,h])

omit [Fintype X] [DecidableEq X] in
theorem add_variance (X : Type) [Fintype X] [DecidableEq X]
    (s : Prob p) (x : A → ℝ) (h : ∑ a, x a * p a = 0) :
    ∑ v : X → A, (∑ i, x (v i)) ^ 2 * joint (fun _ => p) v =
      (Fintype.card X:ℝ) * ∑ a, x a ^ 2 * p a := by
  conv_lhs => simp only [sq,sum_mul,mul_sum]
  rw [sum_comm]
  rw [← nsmul_eq_mul,← card_univ,← sum_const]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp only [cross s x h]
  simp

open Bridge
omit [Fintype X] [DecidableEq X] in
theorem populations (X : Type) [Fintype X] {R : Table A} (s : State R) (v : X → A) :
    (series X R v v).re = joint (fun _ => fun a => (R a a).re) v := by
  have h (a : A) : ((R a a).re:ℂ) = R a a := by
    apply Complex.ext
    · simp
    have e := congrArg Complex.im (entry_symm s.gram a a)
    rw [conj_im] at e
    rw [ofReal_im]
    linarith
  have k : series X R v v = (joint (fun _ => fun a => (R a a).re) v:ℂ) := by
    simp [joint,series,stack,h]
  rw [k,ofReal_re]
end Evidence
end Decision

end ClockNetwork.Intervene.Visibility
