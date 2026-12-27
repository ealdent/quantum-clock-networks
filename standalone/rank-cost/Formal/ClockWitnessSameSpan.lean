import Formal.ClockWitnessCoherent

/-!
The energy grid and the time grid span the same subspace.
This is proved by an explicit change of basis, including an
identity on the entire orthogonal complement.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Witness
open Readout Resonance Register

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

open scoped ComplexConjugate
variable (A B : Family (ZMod d) X) (u : X × X → ℂ)

theorem time_row (i j : ZMod d) :
    dot ((grid (direct A) (inverse B)).vec (i,j)) u =
      ∑ k, four (-i) k * (∑ l, four j l * dot ((grid A B).vec (k,l)) u) := by
  have h : (grid (direct A) (inverse B)).vec (i,j) =
      expand (grid A B).vec (fun z => four i z.1 * four (-j) z.2) := by
    funext z
    change expand A.vec (four i) z.1 * expand B.vec (four (-j)) z.2 = _
    rw [expand,expand,sum_mul,expand,Fintype.sum_prod_type]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun l _ => by simp only [grid,pairWave]; ring
  rw [h,left_sum,Fintype.sum_prod_type]
  simp only [map_mul,four_neg,starRingEnd_self_apply,mul_sum,mul_assoc]

theorem transformed (x : ZMod d → ℂ) : ∑ i, Complex.normSq (∑ k, four i k*x k) = weight x := by
  have g : (fun i => ∑ k, four i k*x k) = expand (tone d).vec x := by
    funext i
    exact sum_congr rfl fun k _ => by rw [four_flip i k,mul_comm];rfl
  change weight (fun i => ∑ k, four i k*x k) = _
  rw [g]
  apply Complex.ofReal_injective
  rw [← dot_self,← dot_self,Family.coordinates]

theorem same_span : selected (direct A) (inverse B) u = selected A B u := by
  let f (j k : ZMod d) := ∑ l, four j l * dot ((grid A B).vec (k,l)) u
  rw [selected,weight,Fintype.sum_prod_type,sum_comm,selected,weight,Fintype.sum_prod_type]
  have k (j : ZMod d) :
      ∑ i, Complex.normSq (dot ((grid (direct A) (inverse B)).vec (i,j)) u) = weight (f j) := by
    simp only [time_row]
    exact (Equiv.sum_comp (Equiv.neg (ZMod d)) (fun i =>
      Complex.normSq (∑ k, four i k * f j k))).trans (transformed (f j))
  simp only [Family.coefficients,k]
  unfold weight
  rw [sum_comm]
  exact sum_congr rfl fun i _ => transformed (fun j => dot ((grid A B).vec (i,j)) u)

end ClockNetwork.Witness
