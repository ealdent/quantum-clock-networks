import Formal.ClockLagMomentAverage

/-!
Multiply the reduced polynomial by the sign-sensitive cubic. This converts the averaged response into a population witness to which the root-count theorem applies.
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
open Polynomial

theorem monomial (c : ℝ) (k : ℕ) :
    ∃ P : ℝ[X], Witness (2*k+3) P ∧
      ∀ p, P.eval p = PortPoly.skew p * (c * PortPoly.overlap p^k) := by
  induction k with
  | zero =>
    have z := PortCut.initial 0
    refine ⟨C c * PortCut.base 0,⟨(natDegree_C_mul_le _ _).trans z.degree,?_,?_⟩,?_⟩
    · intro p
      rw [eval_mul,eval_C,eval_mul,eval_C,z.reverse,mul_neg]
    · rw [eval_mul,z.zero,mul_zero]
    intro p
    simp only [PortCut.base,PortCut.side,if_pos (by norm_num : (0:ℝ)<1/2),eval_mul,
      eval_C,PortPoly.at_point,eval_sub,eval_one,eval_X,pow_zero,PortPoly.skew]
    ring
  | succ k ih =>
    obtain ⟨P,w,g⟩ := ih
    rw [show 2*(k+1)+3 = 2+(2*k+3) by omega]
    refine ⟨_,PortCut.step w 0,?_⟩
    intro p
    rw [PortCut.value,g,show PortPoly.overlap 0 = 0 by simp [PortPoly.overlap],pow_succ]
    ring

theorem together {P Q : ℝ[X]} (v : Witness n P) (w : Witness n Q) : Witness n (P+Q) :=
  ⟨(natDegree_add_le _ _).trans (max_le v.degree w.degree),
    fun p => by rw [eval_add,v.reverse,w.reverse,eval_add,neg_add],
    by rw [eval_add,v.zero,w.zero,add_zero]⟩

theorem compress (A : Scheme S N) (δ : ℝ) (r : Terms n f) (k : n ≤ N) :
    ∃ P : ℝ[X], Witness (2*(n/4)+3) P ∧
      ∀ p ∈ Set.Ioo (0:ℝ) 1, P.eval p = PortPoly.skew p * A.avg δ f p := by
  induction r with
  | @one c a e m l h b =>
    obtain ⟨P,w,g⟩ := monomial (c*(δ^e*A.coeff e)) (a-reduceBy e)
    have q := (costs l h b).2.1
    exact ⟨P,w.raise (by omega),fun p j => by rw [g,A.retained j l h (b.trans k)]⟩
  | add _ _ i j =>
    obtain ⟨P,v,x⟩ := i k
    obtain ⟨Q,w,y⟩ := j k
    exact ⟨P+Q,together v w,fun p h => by rw [eval_add,x _ h,y _ h,A.linear,mul_add]⟩

end ClockNetwork.LagMoment
