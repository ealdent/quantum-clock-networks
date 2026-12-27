import Formal.ClockOnsetMiddle

/-!
Subtract two ordinary joint probabilities. Their common
constant mode cancels and the remainder recovers the full
target response, with no division by individual label masses.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Onset
open Readout Resonance Register Offset Apparatus Grouped

open FiniteDial Spectrum Storage Density
open scoped ComplexConjugate
namespace Past
variable {A Y : Type} [Fintype A] [Fintype Y] {a t z : ℝ}
namespace Arrangement
variable (P : Arrangement a t z A Y)

def sign (s z r : ℝ) : ℝ := if r < s then -1 else if r < z then 1 else 0

theorem groups :
    (∀ i, sign P.split z (P.rule.time (.inl i)) = 1) ∧
    (∀ i, sign P.split z (P.rule.time (.inr (some i))) = -1) ∧
    sign P.split z (P.rule.time (.inr none)) = 0 := by
  refine ⟨fun i => ?_,fun i => ?_,?_⟩
  · change sign _ _ (P.base.time i) = _
    rw [sign,if_neg (P.middle i).not_gt,if_pos (P.last i)]
  · exact if_pos (P.first i)
  rw [P.anchor.1,sign,if_neg (P.sep.trans P.order).not_gt,if_neg P.order.not_gt]

theorem read {f : ℝ → ℝ} (h : Limited (beats a) f) :
    ∑ i, sign P.split z (P.rule.time i) * (P.rule.prob i * f (P.rule.time i)) =
      f t / 1490 := by
  have e := common P.base P.D.readout h
  rw [Fintype.sum_option] at e
  rw [Fintype.sum_sum_type,Fintype.sum_option]
  simp only [P.groups.1,P.groups.2.1,P.groups.2.2,one_mul,neg_one_mul,zero_mul,zero_add,sum_neg_distrib]
  change (∑ i, P.base.prob i/2 * f (P.base.time i)) +
    -(∑ i, P.D.readout.prob (some i)/2 * f (P.D.readout.time (some i))) = _
  simp only [div_mul_eq_mul_div,← sum_div,e]
  change ((1/745)*f t + _)/2 + -_ = _
  ring

end Arrangement

end Past

end ClockNetwork.Onset
