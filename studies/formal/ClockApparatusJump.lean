import Formal.ClockApparatusJunction

/-!
The write gate shifts the idle pointer by the bank
offset. Its unitarity identifies the exact entries of any
meter that appear in the junction form.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Apparatus
open Readout Resonance Register

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Offset Flag Selection
variable (A B : Family (ZMod d) X) (i : ZMod d) (v : Window d → ℂ)

theorem pick_idle : dot (idle d) v = v (false,0) := by
  simp [dot,Window,Fintype.sum_prod_type,idle,packet,Meter.ket]

theorem idle_layer : layer A B i (idle d) false = signal A B i 0 := by
  funext z
  simp [layer,idle,packet,signal,Offset.attach]

theorem label_empty : layer A B i (label i) false = 0 := by
  funext z
  simp [layer,label,packet,Offset.attach]

theorem idle_jump : jump A B i (idle d) = -signal A B i i := by
  have f : layer A B i (idle d) true = 0 := by
    funext z
    simp [layer,idle,packet,Offset.attach]
  rw [jump,idle_layer,f,read_signal,zero_add,zero_sub]

theorem label_jump : jump A B i (label i) = signal A B i i := by
  rw [jump,label_empty,map_zero,sub_zero]
  rfl

theorem idle_entry :
    dot (layer A B i (idle d) false) (layer A B i v false) = dot (idle d) v := by
  rw [idle_layer,signal,layer,product_dot,Family.orth,if_pos rfl,one_mul,basis_dot,pick_idle]

theorem jump_entry :
    dot (signal A B i i) (jump A B i v) = dot (label i) v - dot (idle d) v := by
  have t : dot (signal A B i i) (layer A B i v true) = dot (label i) v := by
    rw [signal,layer,product_dot,Family.orth,if_pos rfl,one_mul,basis_dot,Flag.pick]
  have k : Offset.write (offsets A B) (layer A B i (idle d) false) = signal A B i i := by
    rw [idle_layer,read_signal,zero_add]
  rw [jump,dot_sub_r,t,← k,(write_unitary _).1,idle_entry]

end ClockNetwork.Apparatus
