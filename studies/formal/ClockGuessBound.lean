import Formal.ClockGuessTerms

/-!
Any uniformly sampled physical orbit of the second clock obeys a
sharp ceiling on agreement. Neither an optimal decoder nor a choice
of uneven elapsed times can exceed it.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Resonance
open Token Circle

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

open Readout
open scoped ComplexConjugate

variable (p : ℝ) (P Q : Dial n q) (e : (n:ZMod q) ≠ 0)
variable (h : Follows (givenAt p P))
include e h

theorem joint_expansion (t : ZMod n) :
    (Q.outcome t (givenAt p P t)).re =
    ((1/2:ℂ)*Q.effect t (rest n q) (rest n q) +
      ((p:ℂ)*(1/2))*Q.effect t (travel false n q) (travel false n q) +
      ((1-(p:ℂ))*(1/2))*Q.effect t (travel true n q) (travel true n q)).re +
      (matchTerm p P Q false t).re + (matchTerm p P Q true t).re := by
  rw [sector_form p P t e,(fixed_populations p P e h t).1,
    (fixed_populations p P e h t).2,Meter.sector_probability]
  simp only [windings,matchTerm,fraction,Bool.false_eq_true,if_false,if_true,
    Complex.ofReal_sub,Complex.ofReal_one,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.re_ofNat,Complex.im_ofNat]
  ring

theorem score_identity (z : ZMod n → ℂ) (unit : ∀ t, z t * conj (z t) = 1)
    (lin : ∀ b t, (fraction p b:ℂ)*crossAt P b t = z t * ((fraction p b:ℂ)*crossAt P b 0)) :
    n * success p P Q = 1 + p*(toneAt P z false * conj (toneAt Q z false)).re +
      (1-p)*(toneAt P z true * conj (toneAt Q z true)).re := by
  have k : (n:ℝ)*success p P Q = ∑ t, (Q.outcome t (givenAt p P t)).re := by
    rw [success,mul_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [scaled_outcome,← Complex.ofReal_natCast,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero]
  rw [k]
  simp only [joint_expansion p P Q e h,sum_add_distrib,← Complex.re_sum,base_success p Q e,
    contribution p P Q z _ unit lin,Complex.one_re]
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.mul_re (fraction p true:ℂ),Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rfl

theorem guess_bound (hp : 0 ≤ p) (hh : p ≤ 1) :
    success p P Q ≤ (1+max p (1-p))/n := by
  obtain ⟨z,k,l⟩ := proportional p P e h
  have a (R : Dial n q) :
      Complex.normSq (toneAt R z false)+Complex.normSq (toneAt R z true) ≤ 1 :=
    (R.arbitrary_budget z (rest n q) k (windings e)).trans (stationary e).2.le
  rw [le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)),mul_comm,
    score_identity p P Q e h z k l]
  linarith only [two_tones p hp hh _ _ _ _ (a P) (a Q)]

theorem agreement_ceiling (hp : 0 ≤ p) (hh : p ≤ 1) : success p P Q ≤ 2/n := by
  have a : max p (1-p) ≤ 1 := max_le hh (by linarith)
  exact (guess_bound p P Q e h hp hh).trans
    (div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _))

end ClockNetwork.Resonance
