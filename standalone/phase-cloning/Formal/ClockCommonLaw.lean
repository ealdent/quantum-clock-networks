import Formal.ClockMeterTrace

/-!
Read the same balanced meter on both rings. Their conditional
fringe has contrast one half even in a reversal-symmetric mixture.
No branch label enters either measurement.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Resonance
open Token Circle

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

open scoped ComplexConjugate

def mix {X : Type} (p : ℝ) (D E : Twin X) : Twin X :=
  fun x y => p * D x y + (1-(p:ℂ)) * E x y
def togetherAt (b : Bool) (q : ℕ) (t : ZMod n) :=
  state (rest n q) (travel b n q) (half * phase false t)
def commonLaw (t j : ZMod n) := (1 + (phase false (t-j)).re / 2) / (n:ℝ)
def decoded (p : ℝ) (q : ℕ) (t : ZMod n) :=
  mix p (togetherAt false q t) (togetherAt true q t)

variable (p : ℝ) (b : Bool) (t j : ZMod n) (e : (n:ZMod q) ≠ 0)
include e

theorem post_read (y z : Basis n q) :
    (n:ℂ)*(reader e).post t (joint b n q) y z = togetherAt b q t y z := by
  rw [joint,Meter.shared,← Meter.adjoint _ _ (rest n q) (travel b n q),moving_read b t e,ground_read,
    paired_read,map_div₀,map_natCast,togetherAt,state]
  have d : (n:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  field_simp
  ring

theorem decoded_states (y z : Basis n q) :
    (n:ℂ)*mix p ((reader e).post t (joint false n q))
      ((reader e).post t (joint true n q)) y z = decoded p q t y z := by
  rw [decoded,mix,mix,← post_read true _ e,← post_read false _ e]
  ring

omit e [NeZero q] [Fact (2 < n)] in
theorem split_phase :
    half * phase false t * conj (half * phase false j) +
    conj (half * phase false t) * (half * phase false j) =
      ((phase false (t-j)).re:ℂ) := by
  have d := Complex.add_conj (phase false (t-j))
  rw [phase_sub,map_mul,starRingEnd_self_apply,Complex.ofReal_mul,Complex.ofReal_ofNat] at d
  rw [map_mul,map_mul,phase_sub]
  linear_combination (phase false t * conj (phase false j) +
    conj (phase false t) * phase false j) * half_norm + d/2

theorem second_read :
    (reader e).outcome j (togetherAt b q t) = (commonLaw t j:ℂ) := by
  rw [togetherAt,Meter.qubit,← Meter.adjoint _ _ (rest n q) (travel b n q),moving_read b j e,
    ground_read,paired_read,map_div₀,map_natCast,commonLaw,Complex.ofReal_div,Complex.ofReal_add,
    Complex.ofReal_one,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_natCast]
  linear_combination split_phase t j / (2*(n:ℂ))

theorem shared_read : (reader e).outcome j (decoded p q t) = (commonLaw t j:ℂ) := by
  unfold decoded mix
  rw [Meter.outcome_linear,second_read,second_read]
  ring

omit e [NeZero q] in
theorem common_total : ∑ j, commonLaw t j = 1 := by
  have k : ∑ j, phase false (t-j) = 0 := by
    simp only [phase_sub,← mul_sum,← map_sum,phase_total,map_zero,mul_zero]
  simp only [commonLaw,← sum_div,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
    ZMod.card,mul_one,← Complex.re_sum,k,Complex.zero_re,zero_div,add_zero]
  exact div_self (by exact_mod_cast NeZero.ne n)

theorem calibrated_post :
    (reader e).outcome j (mix p ((reader e).post t (joint false n q))
        ((reader e).post t (joint true n q))) = ↑(commonLaw t j / n) := by
  let D := mix p ((reader e).post t (joint false n q)) ((reader e).post t (joint true n q))
  have h : (fun x y => (n:ℂ)*D x y + 0*D x y) = decoded p q t := by
    funext x y; rw [zero_mul,add_zero]; exact decoded_states p t e x y
  have k := shared_read p t j e
  rw [← h,Meter.outcome_linear,zero_mul,add_zero] at k
  rw [Complex.ofReal_div,Complex.ofReal_natCast,eq_div_iff (by exact_mod_cast NeZero.ne n),mul_comm]
  exact k

theorem uniform_read : (∑ j, (reader e).outcome j
    (mix p ((reader e).post t (joint false n q)) ((reader e).post t (joint true n q)))) =
    1/(n:ℂ) := by
  simp only [calibrated_post,← Complex.ofReal_sum,← sum_div,common_total,Complex.ofReal_div,
    Complex.ofReal_one,Complex.ofReal_natCast]

end ClockNetwork.Resonance
