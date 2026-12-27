import Formal.ClockSpectrumTransport

/-!
Test an arbitrary device direction on one choice and word. A single
unitary edge tests the difference of its transported endpoints.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Spectrum
open Readout Resonance Register Offset Apparatus

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Selection Universal

variable (A B : Family (ZMod d) X) (w : Device d X → ℂ) (p : Choice d) (l : Flags)
def fiber (t : Space d X) :=
  if t.1=p ∧ t.2.1=l then track A B p l w t.2.2 else 0

theorem slice (q : Choice d) (m : Flags) :
    row (fiber A B w p l) q m = if q=p ∧ m=l then track A B p l w else 0 := by
  funext z
  simp only [row,fiber]
  split <;> rfl

variable (v : Space d X → ℂ)
theorem pick : dot (fiber A B w p l) v = dot (track A B p l w) (row v p l) := by
  rw [dot,Fintype.sum_prod_type,sum_eq_single p]
  · rw [Fintype.sum_prod_type,sum_eq_single l]
    · simp [fiber,row,dot]
    · intro m _ h
      simp [fiber,h]
    simp
  · intro q _ h
    simp [fiber,h]
  simp

theorem wire (x y : Flags) (g : x ≠ y) (U : Operator (Device d X)) (h : Exact U)
    (e : U (track A B p x w) = track A B p y w) :
    dot (row (fiber A B w p l) p y - U (row (fiber A B w p l) p x))
        (row v p y - U (row v p x)) =
      difference (fun m => dot (fiber A B w p m) v) l x y := by
  simp only [slice,eq_self,true_and,Universal.difference,pick]
  by_cases a : y=l
  · subst l
    rw [if_pos rfl,if_neg g,if_neg g,if_pos rfl,map_zero,sub_zero,add_zero]
    exact receive U h _ _ _ _ e.symm
  rw [if_neg a,if_neg a,zero_add,zero_sub]
  split
  next b =>
    subst l
    exact send U h _ _ _ _ e.symm
  simp [dot]

end ClockNetwork.Spectrum
