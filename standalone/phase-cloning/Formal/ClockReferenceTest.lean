import Formal.ClockCompare

/-!
An energy-compatible binary test for the coherent clock.
The no outcome includes the entire orthogonal complement.
A separable state has acceptance probability at most 1/d.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Register
open Readout Resonance

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

open scoped ComplexConjugate

def projectTest (w : X → ℂ) (x : X → ℂ) := Complex.normSq (dot w x)
def overlap (w u v : X → ℂ) := dot u w * dot w v

variable (w : X → ℂ)
theorem overlap_prob (u : X → ℂ) :
    overlap w u u = (projectTest w u:ℂ) := by
  rw [overlap,projectTest,← Complex.mul_conj,dual,mul_comm]

def verify (h : weight w = 1) : Meter 2 X where
  effect t u v := if t = 0 then overlap w u v else dot u v - overlap w u v
  adjoint t u v := by
    split <;> simp only [overlap,map_mul,map_sub,dual] <;> ring
  linear t u v z a b := by
    split <;> simp only [overlap,linear_dot] <;> ring
  nonneg t u := by
    have k := Readout.cauchy w u
    rw [h,one_mul] at k
    split
    · rw [overlap_prob,Complex.ofReal_re]; exact Complex.normSq_nonneg _
    rw [overlap_prob,dot_self,Complex.sub_re,Complex.ofReal_re,Complex.ofReal_re]
    exact sub_nonneg.mpr k
  total u v := by
    have p (t : ZMod 2) :
        (if t = 0 then overlap w u v else dot u v - overlap w u v) =
        (dot u v-overlap w u v) + (if t = 0 then 2*overlap w u v-dot u v else 0) := by
      split <;> ring
    simp only [p,sum_add_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul,Nat.cast_ofNat,
      sum_ite_eq',mem_univ,if_true]
    ring

theorem accepts (h : weight w = 1) (u : X → ℂ) :
    ((verify w h).effect 0 u u).re = projectTest w u := by
  simp only [verify,if_true,overlap_prob,Complex.ofReal_re]

theorem commutes (G : Operator X) (h : weight w = 1) (s : SymmetricOp G) (E : ℝ)
    (e : Eigen G E w) : Invariant G (verify w h) := by
  intro t u v
  have a : overlap w (G u) v = overlap w u (G v) := by
    rw [overlap,overlap,dot_before s E w e,dot_after s E w e]; ring
  simp only [verify,a,s u v]

variable (A B : Family (ZMod d) X)
theorem product_test (u v : X → ℂ) :
    projectTest (shared A B) (pairWave u v) ≤ weight u * weight v / d := by
  let a := fun k => conj (A.coefficients u k)
  have eq : dot (shared A B) (pairWave u v) = amp d * dot a (B.coefficients v) := by
    rw [shared,left_sum]
    conv_rhs => rw [dot,mul_sum]
    simp only [togetherFamily,amp_real,pair_dot,a,starRingEnd_self_apply,Family.coefficients]
  have h : weight a ≤ weight u := by
    simpa only [weight,a,Complex.normSq_conj] using A.bessel u
  have e := (Readout.cauchy a (B.coefficients v)).trans
    (mul_le_mul h (B.bessel v) (weight_nn _) (weight_nn _))
  rw [projectTest,eq,map_mul,amp_unit,one_div,inv_mul_eq_div]
  exact div_le_div_of_nonneg_right e (Nat.cast_nonneg _)

theorem pair_weight (u v : X → ℂ) :
    weight (pairWave u v) = weight u * weight v := by
  apply Complex.ofReal_injective
  rw [← dot_self,pair_dot,dot_self,dot_self,Complex.ofReal_mul]

theorem separable_test {I : Type} [Fintype I] (x : I → X × X → ℂ)
    (h : ∀ i, ∃ u v, x i = pairWave u v) (p : ∑ i, weight (x i) = 1) :
    ∑ i, projectTest (shared A B) (x i) ≤ 1/(d:ℝ) := by
  rw [← p,sum_div]
  refine sum_le_sum fun i _ => ?_
  obtain ⟨u,v,k⟩ := h i
  rw [k,pair_weight]; exact product_test A B u v

end ClockNetwork.Register
