import Formal.ClockWitnessFourier

/-!
Condition on a Fourier residue q. The two integer representatives
of the energy difference have mean zero and variance q(d-q).
A polynomial identity avoids any ambiguity at the wrap.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Witness
open Readout Resonance Register

variable {d : ℕ} [NeZero d]

def shift (i j : ZMod d) := (j.val:ℝ) - (i.val:ℝ)
def cost (q : ZMod d) := (q.val:ℝ) * (d - (q.val:ℝ))

theorem average (q : ZMod d) : ∑ i, shift i (i-q) = 0 := by
  unfold shift
  rw [sum_sub_distrib]
  exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.subRight q) (fun i => (i.val:ℝ)))

theorem two_shifts (q i : ZMod d) :
    shift i (i-q) = -(q.val:ℝ) ∨ shift i (i-q) = d - (q.val:ℝ) := by
  by_cases p : q.val ≤ i.val
  · left
    rw [shift,ZMod.val_sub p,Nat.cast_sub p];ring
  right
  have e := ZMod.val_lt q
  have h : (i-q).val = d-(q.val-i.val) := by
    haveI : NeZero (q-i) := ⟨sub_ne_zero.mpr (fun k => p (le_of_eq (congrArg ZMod.val k)))⟩
    rw [← neg_sub q i,ZMod.val_neg_of_ne_zero (q-i),
      ZMod.val_sub (le_of_not_ge p)]
  rw [shift,h,Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
  ring

theorem second (q : ZMod d) :
    ∑ i, (shift i (i-q))^2 = (d:ℝ)*cost q := by
  have k (i : ZMod d) : shift i (i-q)^2 =
      ((d:ℝ)-2*q.val)*shift i (i-q) + cost q := by
    unfold cost
    rcases two_shifts q i with h|h <;> rw [h] <;> ring
  simp only [k,sum_add_distrib,← mul_sum,average,mul_zero,zero_add,sum_const,card_univ,
    ZMod.card,nsmul_eq_mul]

theorem cost_nn (q : ZMod d) : 0 ≤ cost q := by
  have h : (q.val:ℝ) < d := by exact_mod_cast q.val_lt
  exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr h.le)

theorem cost_pos {q : ZMod d} (h : q ≠ 0) : 0 < cost q := by
  have e : 0 < (q.val:ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero ((mt (ZMod.val_eq_zero q).mp) h)
  exact mul_pos e (sub_pos.mpr (by exact_mod_cast q.val_lt))

end ClockNetwork.Witness
