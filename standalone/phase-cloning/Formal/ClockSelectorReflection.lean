import Formal.ClockSelectorPhysical

/-!
Reflect a path of m+1 positions into a cycle twice as long.
The two copies meet at equal values, so the extra edges cost
nothing. This will give the sharp constant with both endpoints.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Selection
open Readout Resonance Register

variable {m : ℕ}

abbrev Double (m : ℕ) := ZMod (2 * (m+1))

def up (k : Cut m) : Double m := k.val
def down (k : Cut m) : Double m := -(up k + 1)

theorem up_val (k : Cut m) : (up k).val = k.val := ZMod.val_natCast_of_lt (by omega)
theorem next_val (k : Cut m) : (up k+1).val = k.val+1 := by
  rw [up,← Nat.cast_add_one,ZMod.val_natCast_of_lt (by omega)]

theorem down_val (k : Cut m) : (down k).val = 2*(m+1)-(k.val+1) := by
  haveI : NeZero (up k+1) := by
    constructor
    intro h
    have t := next_val k
    rw [h,ZMod.val_zero] at t
    omega
  rw [down,ZMod.val_neg_of_ne_zero,next_val]

theorem halves (m : ℕ) : Function.Bijective (Sum.elim up down : Cut m ⊕ Cut m → Double m) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_,by simp [Double,Fintype.card_sum,ZMod.card,two_mul,Cut]⟩
  rintro (a|a) (b|b) h
  all_goals
    have p := congrArg ZMod.val h
    simp only [Sum.elim_inl,Sum.elim_inr,up_val,down_val] at p
    try simp only [Sum.inl.injEq,Sum.inr.injEq,Fin.ext_iff]
    omega

def arc (x : Double m) : Cut m :=
  if h : x.val < m+1 then ⟨x.val,h⟩ else ⟨2*(m+1)-(x.val+1),by omega⟩

theorem arc_up (k : Cut m) : arc (up k) = k := by
  apply Fin.ext
  rw [arc,dif_pos (by rw [up_val];exact k.isLt)]
  exact up_val _

theorem arc_down (k : Cut m) : arc (down k) = k := by
  apply Fin.ext
  rw [arc,dif_neg (by rw [down_val];omega)]
  simp only [down_val]; omega

theorem next_up (i : Fin m) : up i.castSucc + 1 = up i.succ := by
  apply ZMod.val_injective
  rw [next_val,up_val]; rfl

theorem next_down (i : Fin m) : down i.succ + 1 = down i.castSucc := by
  rw [down,down,← next_up]; ring

theorem at_top (m : ℕ) : up (Fin.last m) + 1 = down (Fin.last m) := by
  apply ZMod.val_injective
  rw [next_val,down_val,Fin.val_last]; omega

theorem at_bottom (m : ℕ) : down (0:Cut m) + 1 = up (0:Cut m) := by
  simp [down,up]

theorem double_sum {M : Type} [AddCommMonoid M] (f : Double m → M) :
    ∑ x, f x = (∑ i, f (up i)) + ∑ i, f (down i) := by
  rw [← Equiv.sum_comp (Equiv.ofBijective _ (halves m)) f,Fintype.sum_sum_type]; rfl

end ClockNetwork.Selection
