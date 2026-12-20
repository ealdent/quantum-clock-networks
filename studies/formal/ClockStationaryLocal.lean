import Formal.ClockStationaryBalance

/-!
Discarding the marker restricts exactly readable effects to those
commuting with the recorded operator. Joint access can remove that
restriction without changing the total energy.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Stationary
open Readout Resonance Register Offset Apparatus Grouped

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z]
variable {H P : Operator X}
variable {K F M : Operator X} {E : I → ℝ} (B : Bands K E)

open Witness
variable (s : SymmetricOp K)

include s in
theorem alone (m : Effect M) :
    (∃ N, Effect N ∧ ∀ u, mean (joined N 0) (mark B u) = mean M u) ↔ Commute K M := by
  constructor
  · rintro ⟨N,p,g⟩
    have q : pinch B N = M := by
      apply by_mean (effect B N p).herm m.herm
      intro u
      rw [← discard B]
      exact g u
    rw [← q]
    exact conserved B N s
  intro c
  exact ⟨M,m,fun u => by rw [discard,fixed B m.herm c]⟩

include s in
theorem diagonal {N : Operator I} (u : X → ℂ) :
    mean (joined 0 N) (mark B u) =
      ∑ i, weight (B.part i u) * mean N (Meter.ket i) := by
  have e : mark B u = ∑ i, product (B.part i u) (Meter.ket i) := by
    funext ⟨x,i⟩
    simp [product,Meter.ket,entry]
  rw [mean,e,map_sum,Selection.dot_sum_r,Complex.re_sum]
  apply sum_congr rfl
  intro i _
  rw [Universal.tensor_action,LinearMap.zero_apply,show product (0:X → ℂ) (Meter.ket i)=0
    by ext; simp [product],zero_add,dot_sum_left,sum_eq_single i]
  · rw [dot_product,dot_self,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,mean]
  · intro j _ h
    rw [dot_product,← B.herm,B.split s,if_neg h]
    simp [dot]
  simp

end ClockNetwork.Stationary
