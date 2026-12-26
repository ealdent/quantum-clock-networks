import Formal.ClockOffsetTensor

/-!
Propagate an arbitrary initial device vector instead of
only the intended alignment. The two dials commute on
all inputs. All valid transports preserve inner products.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Offset
open Readout Resonance Register

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

open Selection

theorem dot_of_isometry (U : Operator X) (h : Isometric U) (v w : X → ℂ) :
    dot (U v) (U w) = dot v w := by
  have f (c : ℂ) :
      c*dot (U v) (U w)+starRingEnd ℂ c*dot (U w) (U v) =
      c*dot v w+starRingEnd ℂ c*dot w v := by
    have g : dot (U (v-c • w)) (U (v-c • w)) = dot (v-c • w) (v-c • w) := by
      rw [dot_self,dot_self,h]
    simp only [map_sub,map_smul,dot_sub_r,dot_sub_l,dot_scale_r,dot_scale_l] at g
    simp only [dot_self,h v,h w] at g
    linear_combination -g
  have a := f 1
  have b := f Complex.I
  rw [map_one] at a
  rw [Complex.conj_I] at b
  linear_combination (norm := ring_nf) a / 2 - Complex.I * b / 2
  rw [Complex.I_sq]
  ring

variable (A B : Family (ZMod d) X) (p : Choice d)
theorem disjoint : Commute (first A p.1) (second B p.2) :=
  lift_commute _ _ _ _ (lift_commute _ _ _ _ (Commute.zero_right _) (Commute.zero_left _))
    (Commute.zero_left 0)

def carry : Flags → Operator (Device d X)
  | (false,false,false) => 1
  | (true,false,false) => first A p.1
  | (false,true,false) => second B p.2
  | (true,true,false) => second B p.2 * first A p.1
  | (true,true,true) => write (offsets A B) * (second B p.2 * first A p.1)
  | _ => 0

theorem carry_norm (l : Flags) (h : valid l) : Isometric (carry A B p l) := by
  intro u
  rcases l with ⟨_|_,_|_,_|_⟩ <;>
    simp [valid,carry,Module.End.mul_apply,first_norm A p.1 _,second_norm B p.2 _,
      write_norm (offsets A B) _] at *

theorem intended (l : Flags) :
    carry A B p l (initialState A B) = answer A B p l := by
  rcases l with ⟨_|_,_|_,_|_⟩ <;>
    simp [carry,Module.End.mul_apply,initialState,answer,valid,lag,record,
      first_signal,second_signal,read_signal]

end ClockNetwork.Offset
