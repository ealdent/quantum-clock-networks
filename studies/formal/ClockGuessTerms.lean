import Formal.ClockGuessOrbit

/-!
Reduce the average success of an arbitrary second reader to two
products of phase coefficients. No direction is communicated and
the second reader uses one fixed measurement.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Resonance
open Token Circle

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

open Readout
open scoped ComplexConjugate

variable (p : ℝ) (P Q : Dial n q) (z : ZMod n → ℂ) (b : Bool)
def toneAt (P : Dial n q) (z : ZMod n → ℂ) (b : Bool) :=
  P.amplitudeAt z (rest n q) (travel b n q)

def matchTerm (p : ℝ) (P Q : Dial n q) (b : Bool) (t : ZMod n) :=
  2 * (fraction p b:ℂ) * crossAt P b t * conj (Q.effect t (rest n q) (travel b n q))

variable (unit : ∀ t, z t * conj (z t) = 1)
variable (lin : ∀ b t, (fraction p b:ℂ)*crossAt P b t = z t * ((fraction p b:ℂ)*crossAt P b 0))
include unit lin

theorem initial_tone :
    (fraction p b:ℂ) * toneAt P z b = 2 * (fraction p b:ℂ) * crossAt P b 0 := by
  let a := (fraction p b:ℂ)
  have h (t) : (n:ℂ)*(a*(conj (z t)*P.effect t (rest n q) (travel b n q))) =
      2*a*crossAt P b 0 := by
    have w := lin b t
    have c : (n:ℂ)*(a*(conj (z t)*P.effect t (rest n q) (travel b n q))) =
        2*conj (z t)*(↑(fraction p b)*crossAt P b t) := by unfold a crossAt; ring
    rw [c,w]
    unfold a
    linear_combination 2*↑(fraction p b)*crossAt P b 0 * unit t
  apply mul_left_cancel₀ (by exact_mod_cast NeZero.ne n : (n:ℂ) ≠ 0)
  change (n:ℂ)*(a* ∑ t, conj (z t) * P.effect t (rest n q) (travel b n q)) =
    n * (2*a*crossAt P b 0)
  simp only [mul_sum,h,sum_const,card_univ,ZMod.card,nsmul_eq_mul]

theorem contribution :
    (∑ t, matchTerm p P Q b t) = fraction p b * (toneAt P z b * conj (toneAt Q z b)) := by
  rw [← mul_assoc,initial_tone p P z b unit lin]
  unfold toneAt Meter.amplitudeAt
  rw [map_sum,mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [matchTerm,map_mul,starRingEnd_self_apply,mul_assoc (2:ℂ) (fraction p b:ℂ),
    lin b t]
  ring

omit unit lin in
theorem base_success (e : (n:ZMod q) ≠ 0) :
    (∑ t, ((1/2:ℂ)*Q.effect t (rest n q) (rest n q) +
      ((p:ℂ)*(1/2))*Q.effect t (travel false n q) (travel false n q) +
      ((1-(p:ℂ))*(1/2))*Q.effect t (travel true n q) (travel true n q))) = 1 := by
  simp only [sum_add_distrib,← mul_sum,Q.total,dot_self,(stationary e).2,
    (traveling false e).2,(traveling true e).2,Complex.ofReal_one]
  ring

end ClockNetwork.Resonance
