import Formal.ClockNearbyLimit

/-!
A first phase coefficient with arbitrary angles assigned to
the labels. This permits a clock that samples its orbit unevenly
or out of order. The two transitions still share one unit budget.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Resonance
open Readout

variable {X : Type} [Fintype X]

open scoped ComplexConjugate
namespace Meter
variable {n : ℕ} [NeZero n] (P : Meter n X) (z : ZMod n → ℂ)
variable (u v : X → ℂ)

def amplitudeAt (u v : X → ℂ) := ∑ t, conj (z t) * P.effect t u v

variable (unit : ∀ t, z t * conj (z t) = 1)
include unit

theorem test_angle (t : ZMod n) :
    2*(conj (z t)*P.effect t u v).re ≤ (P.effect t u u).re + (P.effect t v v).re := by
  have k : P.effect t (fun x => (1:ℂ)*v x+(-z t)*u x) (fun x => (1:ℂ)*v x+(-z t)*u x) =
      P.effect t v v + P.effect t u u - conj (z t)*P.effect t u v -
        conj (conj (z t)*P.effect t u v) := by
    rw [P.left,P.linear,P.linear,map_one,map_neg,map_mul,starRingEnd_self_apply,P.adjoint]
    linear_combination P.effect t u u * unit t
  have v := P.nonneg t (fun x => (1:ℂ)*v x+(-z t)*u x)
  rw [k,Complex.sub_re,Complex.sub_re,Complex.add_re,Complex.conj_re] at v
  linarith

theorem arbitrary_budget (M : Modes X) :
    Complex.normSq (P.amplitudeAt z u M.g) + Complex.normSq (P.amplitudeAt z u M.h) ≤ weight u := by
  let a := P.amplitudeAt z u M.g
  let b := P.amplitudeAt z u M.h
  let w x := conj a*M.g x+conj b*M.h x
  have k := sum_le_sum (s:=univ) fun t _ => P.test_angle z u w unit t
  rw [← mul_sum,← Complex.re_sum,sum_add_distrib,← Complex.re_sum,← Complex.re_sum,P.total,
    P.total,dot_self,dot_self,Complex.ofReal_re,Complex.ofReal_re] at k
  have e : (∑ t, conj (z t)*P.effect t u w) = conj a * a + conj b * b := by
    change P.amplitudeAt z u (fun x => conj a*M.g x+conj b*M.h x) =
      conj a * P.amplitudeAt z u M.g + conj b * P.amplitudeAt z u M.h
    simp only [amplitudeAt,mul_sum,← sum_add_distrib,P.linear]
    exact sum_congr rfl fun _ _ => by ring
  rw [e,mul_comm (conj a),mul_comm (conj b),Complex.mul_conj,Complex.mul_conj,
    Complex.add_re,Complex.ofReal_re,Complex.ofReal_re] at k
  unfold w at k
  rw [superposition_weight,Complex.normSq_conj,Complex.normSq_conj] at k
  change Complex.normSq a + Complex.normSq b ≤ _
  linarith

end Meter

theorem overlap_le (a b : ℂ) :
    2 * (a * conj b).re ≤ Complex.normSq a + Complex.normSq b := by
  have k := Complex.normSq_nonneg (a-b)
  rw [Complex.normSq_sub] at k
  linarith

theorem two_tones (p : ℝ) (hp : 0 ≤ p) (hh : p ≤ 1) (a b c d : ℂ)
    (f : Complex.normSq a+Complex.normSq b ≤ 1)
    (g : Complex.normSq c+Complex.normSq d ≤ 1) :
    p*(a*conj c).re + (1-p)*(b*conj d).re ≤ max p (1-p) := by
  have m := (overlap_le a c)
  have l := (overlap_le b d)
  have h := le_max_left p (1-p)
  have w := le_max_right p (1-p)
  have k := hp.trans h
  linarith only [mul_le_mul_of_nonneg_left m hp,
    mul_le_mul_of_nonneg_left l (sub_nonneg.mpr hh),
    mul_le_mul_of_nonneg_right h (add_nonneg (Complex.normSq_nonneg a) (Complex.normSq_nonneg c)),
    mul_le_mul_of_nonneg_right w (add_nonneg (Complex.normSq_nonneg b) (Complex.normSq_nonneg d)),
    mul_le_mul_of_nonneg_left f k, mul_le_mul_of_nonneg_left g k]

end ClockNetwork.Resonance
