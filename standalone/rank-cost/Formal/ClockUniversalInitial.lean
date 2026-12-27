import Formal.ClockUniversalSuperposition

/-!
In the common observable, the flat replacement equates
the diagonal blocks for any two values on one wire.
The reference vectors are arbitrary and may differ.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Universal
open Readout Resonance Register Offset

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Selection
variable (d2 : 2 ≤ d) (L : Model d X Y) (T : Operator (Space d X × Y))
variable (t : Sharp L T) (i : Bool) (x y : ZMod d) (r s : Y → ℂ)
include d2 t

theorem start_left :
    dot (∑ z, col L (arrange i z y) start r) (T (col L (arrange i x y) start s)) =
      entry L T (arrange i x y) (arrange i x y) start start r s := by
  rw [dot]
  simp only [sum_apply,map_sum,sum_mul]
  rw [sum_comm,sum_eq_single x]
  · rfl
  · intro j _ g
    exact initial_cross d2 L T t _ _ (different_choice i j y x g) r s
  simp

theorem start_right :
    dot (col L (arrange i x y) start r) (T (∑ z, col L (arrange i z y) start s)) =
      entry L T (arrange i x y) (arrange i x y) start start r s := by
  rw [map_sum,dot]
  simp only [sum_apply,mul_sum]
  rw [sum_comm,sum_eq_single x]
  · rfl
  · intro j _ g
    exact initial_cross d2 L T t _ _ (different_choice i x y j (Ne.symm g)) r s
  simp

theorem same_dial (c : Coherent L T) (z : ZMod d) :
    entry L T (arrange i x y) (arrange i x y) start start r s =
    entry L T (arrange i z y) (arrange i z y) start start r s := by
  by_cases a : x=z
  · rw [a]
  have j := initial_cross d2 L T t _ _ (different_choice i x y z a) r s
  unfold entry at j
  have u := transfer (change_herm i _ _) (subtract_commutes L T _ _ _ (c i) (t i 0))
    (col L (arrange i x y) start r) (col L (arrange i z y) start s)
  rw [superposition,superposition,dot_sub_l,map_sub,dot_sub_r,map_smul,dot_scale_l,dot_scale_r,
    start_left d2 L T t,start_right d2 L T t,map_div₀,map_one,Complex.conj_natCast] at u
  have o (w : Space d X × Y → ℂ) : dot 0 w = 0 ∧ dot w 0 = 0 := by simp [dot]
  have w : (1:ℂ)/d ≠ 0 := one_div_ne_zero (by exact_mod_cast NeZero.ne d)
  split_ifs at u <;> simp only [j,map_zero,(o _).1,(o _).2] at u <;>
    exact mul_left_cancel₀ w (sub_right_inj.mp u.symm)

end ClockNetwork.Universal
