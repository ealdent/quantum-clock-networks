import Formal.ClockMonitorNecessary

/-!
Reduce the real response of the physical observer.
Each of the four uncompleted stages has a zero pointer
and the completed stage has the true difference. The
reference may be measured coherently with the pointer.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Monitor
open Readout Resonance Register Offset Universal

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Apparatus
variable (L : Model d X Y) (M : Test d Y) (r : Y → ℂ)
variable (p : Choice d) (l : Flags) (s j : ZMod d)

def history := product (sharpState L p) r

theorem history_part (q : Choice d) (z : X × X) :
    Apparatus.slice split (history L r p) (q,l,z) =
      if p=q ∧ valid l then (amp 5*(offsets L.A L.B).vec (lag p l) z) •
        packet (Offset.record p l) r else 0 := by
  funext t
  by_cases h : p=q
  · subst q
    by_cases a : valid l
    · simp only [Apparatus.slice,split,Equiv.coe_fn_mk,history,product,sharpState,
        Offset.prepare,encode,inputs,pairWave,Meter.ket,if_true,mul_one,
        Offset.answer,if_pos a,signal,Offset.attach,packet,Pi.smul_apply,smul_eq_mul,true_and]
      ring
    simp [Apparatus.slice,split,history,product,sharpState,Offset.prepare,encode,
      Offset.answer,a]
  have k : p.1 ≠ q.1 ∨ p.2 ≠ q.2 :=
    or_iff_not_imp_left.mpr fun j w => h (Prod.ext (not_not.mp j) w)
  rcases k with v|v <;>
    simp [Apparatus.slice,split,history,product,sharpState,Offset.prepare,encode,inputs,
      pairWave,Meter.ket,h,v]

theorem one_word (q : Choice d) :
    ∑ z : X × X, mean (M l.2.2) (Apparatus.slice split (history L r p) (q,l,z)) =
      if p=q ∧ valid l then chance M r l.2.2 (Offset.record p l) / 5 else 0 := by
  simp_rw [history_part]
  split
  next =>
    simp only [scaled_mean,map_mul,amp_unit,← sum_mul,← mul_sum]
    have e : weight ((offsets L.A L.B).vec (lag p l)) = 1 := by
      apply Complex.ofReal_injective
      rw [← dot_self,Family.orth,if_pos rfl,Complex.ofReal_one]
    unfold weight at e
    rw [e,chance]
    norm_num
    ring
  next => simp [mean,dot]

theorem response : outcome L (watch M X) r p =
    (4*chance M r false 0 + chance M r true (Event.lag p))/5 := by
  rw [outcome,mean]
  change mean (watch M X) (history L r p) = _
  rw [watch,split_mean,Fintype.sum_prod_type,sum_eq_single p]
  · rw [Fintype.sum_prod_type]
    simp only [one_word,flags_sum]
    simp [valid,Offset.record,Offset.start,onlyA,onlyB,both,stored,Event.lag]
    ring
  · intro q _ a
    rw [Fintype.sum_prod_type]
    simp only [one_word,Ne.symm a,false_and,if_false,sum_const_zero]
  simp

end ClockNetwork.Monitor
