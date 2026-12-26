import Formal.ClockOffsetLocal

/-!
The source and pointer are separate degrees of freedom.
Act on the first or second bank while carrying a spectator
pointer, then compare. There is no order constraint between
the two disjoint controls.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Offset
open Readout Resonance Register

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

open Witness
abbrev Device (d : ℕ) (X : Type) := (X × X) × ZMod d

variable (A B : Family (ZMod d) X) (s x y j : ZMod d)
def signal := attach ((offsets A B).vec s) (Meter.ket j)
def first := joined (onFirst A x) (0:Operator (ZMod d))
def second := joined (onSecond B y) (0:Operator (ZMod d))

omit [Fintype X] [NeZero d] in
theorem spectator (U : Operator (X × X)) (v : X × X → ℂ) (w : ZMod d → ℂ) :
    joined U 0 (attach v w) = attach (U v) w := by
  funext z
  change U (fun x => v x * w z.2) z.1 + (0:ℂ) = U v z.1 * w z.2
  have h : (fun x => v x * w z.2) = w z.2 • v := funext fun _ => mul_comm ..
  rw [h,map_smul,Pi.smul_apply,smul_eq_mul,add_zero,mul_comm]

theorem first_signal :
    first A x (signal A B s j) = signal A B (s+x) j := by
  rw [signal,first,spectator,first_moves];rfl

theorem second_signal :
    second B y (signal A B s j) = signal A B (s-y) j := by
  rw [signal,second,spectator,second_moves];rfl

theorem read_signal :
    write (offsets A B) (signal A B s j) = signal A B s (j+s) :=
  translate_pointer _ _ _

theorem signal_unit : weight (signal A B s j) = 1 := by
  apply Complex.ofReal_injective
  rw [← dot_self,signal,product_dot,Family.orth,if_pos rfl,one_mul,Complex.ofReal_one]
  simp [dot,Meter.ket]

theorem both_orders :
    write (offsets A B) (second B y (first A x (signal A B 0 0))) =
        signal A B (x-y) (x-y) ∧
    write (offsets A B) (first A x (second B y (signal A B 0 0))) =
        signal A B (x-y) (x-y) := by
  rw [first_signal,second_signal,second_signal,first_signal,read_signal,read_signal,
    zero_add,zero_add,zero_add,show 0 - y+x = x-y by abel]
  exact ⟨rfl,rfl⟩

end ClockNetwork.Offset
