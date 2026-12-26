import Formal.ClockSelectorHarmonic

/-!
Restrict the reflected harmonic to the path. It is nonzero
and has zero mean, and it attains the sharp path energy.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Selection
open Readout Resonance Register

variable {m : ℕ}

def firstMode (m : ℕ) (j : Cut m) := cosine (up j)

theorem catches (m : ℕ) : reflect (firstMode m) = cosine := by
  funext z
  obtain ⟨k,rfl⟩ := (halves m).surjective z
  cases k with
  | inl k => simp only [Sum.elim_inl,reflect,arc_up,firstMode]
  | inr k =>
    simp only [Sum.elim_inr,reflect,arc_down,firstMode]
    rw [show down k = opposite (up k) by unfold opposite down;ring,cosine_equal]

theorem not_zero (hm : 0 < m) : firstMode m 0 ≠ 0 := by
  intro h
  have e : ZMod.stdAddChar (-1:Double m) = -1 := by
    simp only [firstMode,up,Fin.val_zero,Nat.cast_zero,cosine,opposite,sub_zero,note,
      AddChar.map_zero_eq_one] at h
    exact eq_neg_of_add_eq_zero_left ((add_comm ..).trans h)
  have p : (-1:Double m)+(-1) = 0 := ZMod.injective_stdAddChar (by
    rw [AddChar.map_add_eq_mul,e,AddChar.map_zero_eq_one,neg_mul_neg,one_mul])
  have k : ((2:ℕ):Double m) = 0 := by push_cast; linear_combination -p
  have g := congrArg ZMod.val k
  rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_zero] at g
  omega

theorem positive_mode (hm : 0 < m) : 0 < weight (firstMode m) := by
  refine lt_of_le_of_ne (weight_nn _) ?_
  intro p
  exact not_zero hm (congrFun ((weight_zero _).mp p.symm) 0)

theorem centered (hm : 0 < m) : ∑ i, firstMode m i = 0 := by
  haveI : Fact (2 < 2*(m+1)) := ⟨by omega⟩
  have k := double_total (firstMode m)
  rw [catches,cosine_sum] at k
  exact (mul_eq_zero.mp k.symm).resolve_left (by norm_num)

theorem first_mode (hm : 0 < m) :
    strain (firstMode m) = rate m * weight (firstMode m) := by
  haveI : Fact (2 < 2*(m+1)) := ⟨by omega⟩
  have k := cosine_exact (n:=2*(m+1))
  rw [← catches,double_mass,double_cost] at k
  unfold rate
  linarith

end ClockNetwork.Selection
