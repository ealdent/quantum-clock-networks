import Formal.ClockToleranceCorner

/-!
The stripe outputs get contributions from the correct
input and the distant block. Apply the same two-term
Cauchy inequality to each of the two directions.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Tolerance
open Readout Resonance Register Offset Universal

variable {d : ℕ} [NeZero d]

variable (S : Scheme (n d)) (p : Choice d)
variable (a b : ℂ) (u : Choice d → ℂ)
variable (h : Complex.normSq a ≤ 1) (k : Complex.normSq b ≤ 1)
omit [NeZero d] in
theorem nn_cost : 0 ≤ S.cost := add_nonneg (sq_nonneg _) (sq_nonneg _)

include h k
theorem armA (i : ZMod d) (m : i ∈ rest p.1) :
    masses (output S p a b u) (i,p.2) ≤
      S.cost*(masses u p+n d*∑ j ∈ rest p.2, masses u (i,j)) := by
  have c := sum_bound (rest p.2) (fun j => u (i,j))
  rw [size_rest] at c
  rw [masses,first_side S p a b u i m]
  exact (switched _ _ h k _ _).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl c) (nn_cost S))

theorem armB (j : ZMod d) (m : j ∈ rest p.2) :
    masses (output S p a b u) (p.1,j) ≤
      S.cost*(masses u p+n d*∑ i ∈ rest p.1, masses u (i,j)) := by
  have c := sum_bound (rest p.1) (fun i => u (i,j))
  rw [size_rest] at c
  rw [masses,second_side S p a b u j m]
  exact (switched _ _ k h _ _).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl c) (nn_cost S))

theorem stripes :
    sides p (masses (output S p a b u)) ≤ 2*n d*S.cost*(masses u p+remote p (masses u)) := by
  rw [sides,sideA,sideB]
  refine (add_le_add (sum_le_sum (armA S p a b u h k)) (sum_le_sum (armB S p a b u h k))).trans_eq ?_
  simp only [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,size_rest,remote]
  rw [sum_comm]
  ring

theorem output_bound :
    weight (output S p a b u) ≤ 2*n d*S.cost * weight u := by
  change (∑ q, masses _ q) ≤ _ * ∑ q, masses _ q
  rw [grid p,grid p (masses u)]
  have w := add_le_add (add_le_add (corner_bound S p a b u h k) (stripes S p a b u h k))
    (outside_bound S p a b u h k)
  refine w.trans_eq ?_
  unfold Scheme.cost disk
  ring

end ClockNetwork.Tolerance
