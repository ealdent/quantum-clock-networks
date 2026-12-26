import Formal.ClockOffsetIsometry

/-!
Fix the opposite setting and expose the source wire.
While this source is inactive all components on the
remaining factors are independent of its value.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Offset
open Readout Resonance Register

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

/-- True selects the first bank. False selects the second. -/
def arrange (i : Bool) (x y : ZMod d) : Choice d := if i then (x,y) else (y,x)
def ready (i : Bool) (l : Flags) : Prop := (if i then l.1 else l.2.1) = false
def line (z : Policy d) (i : Bool) (y x : ZMod d) := z (arrange i x y)
def port (u : Space d X → ℂ) (i : Bool) (l : Flags) (y : ZMod d)
    (k : Device d X) (x : ZMod d) := u (arrange i x y,l,k)

variable (A B : Family (ZMod d) X) (i : Bool) (l : Flags) (y : ZMod d)

theorem local_ready (x : ZMod d) (h : ready i l) :
    answer A B (arrange i x y) l = answer A B (arrange i 0 y) l := by
  rcases l with ⟨_|_,_|_,_|_⟩ <;> cases i <;>
    simp [ready,arrange,answer,valid,lag,record] at *

theorem private_wire (z : Policy d) (k : Device d X) (h : ready i l) :
    port (encode A B z) i l y k =
      (amp 5 * answer A B (arrange i 0 y) l k) • line z i y := by
  funext x
  rw [port,encode,local_ready A B i l y x h,Pi.smul_apply,smul_eq_mul,line]
  ring

theorem ready_count (c : ℂ) :
    ∑ l : Flags, (if ready i l then (if valid l then c else 0) else 0) = 2*c := by
  rw [flags_sum]
  cases i <;> simp [ready,valid,start,onlyA,onlyB,both,stored,two_mul]

theorem ready_weight (c : ℝ) :
    ∑ l : Flags, (if ready i l then (if valid l then c else 0) else 0) = 2*c := by
  rw [flags_sum]
  cases i <;> simp [ready,valid,start,onlyA,onlyB,both,stored,two_mul]

end ClockNetwork.Offset
