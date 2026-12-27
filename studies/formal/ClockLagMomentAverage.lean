import Formal.ClockLagMomentTerms

/-!
After the positive averaging, a term using two a ports retains at most floor(a/2) powers of the population overlap. This argument is exact for finite step sizes.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LagMoment
open Readout Resonance Register Offset Apparatus Grouped

open Filter Topology
open scoped Real Matrix
variable {N i j e a b k m n : ℕ} {h u δ p t x : ℝ} {S : Set ℝ}
open PortPoly (Witness)
open PortCut (Ordered changes candidates)
variable {f g : ℝ → ℝ → ℝ}

theorem costs (l : a ≤ e) (h : e ≤ 2*a) (b : 2*a ≤ n) :
    reduceBy e ≤ a ∧ a-reduceBy e ≤ n/4 ∧ e ≤ n := by
  unfold reduceBy
  omega

variable (A : Scheme S N)

theorem Scheme.line (h : e ≤ N) (c δ p : ℝ) :
    A.avg δ (term c a e) p =
      c * PortPoly.overlap p ^ a * (δ^e * A.coeff e * (PortPoly.overlap p ^ reduceBy e)⁻¹) := by
  rw [← A.exact_moments p δ e h,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [term,mul_left_comm]

theorem Scheme.retained (g : p ∈ Set.Ioo (0:ℝ) 1) (l : a ≤ e) (h : e ≤ 2*a)
    (b : 2*a ≤ N) (c δ : ℝ) :
    A.avg δ (term c a e) p = c * (δ^e * A.coeff e) * PortPoly.overlap p ^ (a-reduceBy e) := by
  have y : 0 < PortPoly.overlap p := mul_pos g.1 (sub_pos.mpr g.2)
  have o := (costs l h b).1
  have z : PortPoly.overlap p ^ a =
      PortPoly.overlap p ^ (a-reduceBy e) * PortPoly.overlap p ^ reduceBy e := by
    rw [← pow_add,Nat.sub_add_cancel o]
  rw [A.line (h.trans b),z]
  field_simp

theorem Scheme.linear (f g : ℝ → ℝ → ℝ) (δ p : ℝ) :
    A.avg δ (fun x u => f x u + g x u) p = A.avg δ f p + A.avg δ g p := by
  simp only [Scheme.avg,mul_add,sum_add_distrib]

end ClockNetwork.LagMoment
