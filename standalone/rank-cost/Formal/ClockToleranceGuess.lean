import Formal.ClockToleranceUpper

/-!
A classical randomized decision conditioned on the
ordered source pair. Its probabilities depend only on
how many reported labels are correct.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Tolerance
open Readout Resonance Register Offset Universal

variable {d : ℕ} [NeZero d]

variable (S : Scheme (n d)) (p : Choice d)
def answerOf (q : Choice d) :=
  if q=p then S.hit else if adjacent p q then S.near else S.far

omit [NeZero d] in
theorem exchange (q : Choice d) : answerOf S p q = answerOf S q p := by
  have k : adjacent p q ↔ adjacent q p := by
    simp only [adjacent,ne_eq,eq_comm]
  simp only [answerOf,k,eq_comm]

omit [NeZero d] in
theorem answer_nn (q : Choice d) : 0 ≤ answerOf S p q := by
  rw [answerOf]
  split
  · exact S.hit_nn
  split
  · exact S.near_nn
  exact S.far_nn

theorem mass :
    ∑ q, answerOf S p q = 1 := by
  have a : sides p (answerOf S p) = 2*n d*S.near := by
    rw [row_value p _ S.near]
    · rw [nsmul_eq_mul,nsmul_eq_mul,size_rest,size_rest];ring
    · intro i hi
      simp [answerOf,adjacent,Prod.ext_iff,in_rest.mp hi]
    intro j hj
    simp [answerOf,adjacent,Prod.ext_iff,in_rest.mp hj]
  have b : remote p (answerOf S p) = (n d)^2*S.far := by
    have w : remote p (answerOf S p) = ∑ _ ∈ rest p.1, ∑ _ ∈ rest p.2, S.far :=
      sum_congr rfl fun i hi => sum_congr rfl fun j hj => by
        simp [answerOf,adjacent,Prod.ext_iff,in_rest.mp hi,in_rest.mp hj]
    rw [w,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,size_rest,size_rest]
    ring
  rw [grid p,a,b,show answerOf S p p=S.hit from if_pos rfl,S.total]

theorem payouts : ∑ q, answerOf S q p = 1 := by
  simp_rw [fun q => exchange S q p]
  exact mass S p

theorem answer_le (q : Choice d) : answerOf S p q ≤ 1 :=
  (single_le_sum (fun x _ => answer_nn S p x) (mem_univ q)).trans_eq (mass S p)

end ClockNetwork.Tolerance
