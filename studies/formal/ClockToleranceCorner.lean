import Formal.ClockToleranceCauchy

/-!
At the correct input, both wire sums are bounded
by the stripe mass. At all double errors combined,
each stripe coordinate appears d−1 times.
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

def masses (v : Choice d → ℂ) (q : Choice d) := Complex.normSq (v q)
theorem sums :
    Complex.normSq (sideA p u) + Complex.normSq (sideB p u) ≤ n d * sides p (masses u) := by
  have f := sum_bound (rest p.1) (fun i => u (i,p.2))
  have g := sum_bound (rest p.2) (fun j => u (p.1,j))
  rw [size_rest] at f g
  rw [sides,mul_add]
  exact add_le_add f g

include h k
theorem corner_bound :
    masses (output S p a b u) p ≤ 2*n d*S.x^2*sides p (masses u) := by
  rw [masses,corner,map_mul,Complex.normSq_neg,Complex.normSq_ofReal,← sq]
  refine (mul_le_mul_of_nonneg_left (pair_bound _ _ h k) (sq_nonneg S.x)).trans ?_
  have j := mul_le_mul_of_nonneg_left (sums p u) (by positivity : 0 ≤ 2*S.x^2)
  linear_combination j

theorem far_bound (i j : ZMod d) (hi : i ∈ rest p.1) (hj : j ∈ rest p.2) :
    masses (output S p a b u) (i,j) ≤
      2*S.y^2*(masses u (p.1,j)+masses u (i,p.2)) := by
  rw [masses,outside S p a b u i j hi hj,map_mul,Complex.normSq_ofReal,← sq]
  unfold masses
  exact (mul_le_mul_of_nonneg_left (pair_bound _ _ h k) (sq_nonneg S.y)).trans_eq (by ring)

theorem outside_bound :
    remote p (masses (output S p a b u)) ≤ 2*n d*S.y^2*sides p (masses u) := by
  refine (sum_le_sum fun i hi => sum_le_sum fun j hj => far_bound S p a b u h k i j hi hj).trans_eq ?_
  simp only [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,size_rest,sides,sideA,sideB]
  ring

end ClockNetwork.Tolerance
