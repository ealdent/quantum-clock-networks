import Formal.ClockApparatusJump

/-!
The two probes turn a single matrix element into the
difference between a flag probability and its value before
the pointer is written. The arm weights encode visibility.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Apparatus
open Readout Resonance Register

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Offset Flag Selection

variable (A B : Family (ZMod d) X) (i : ZMod d) (η : ℝ)
variable (M : Operator (Window d)) (h : SymmetricOp M)
include h
theorem read_imbalance :
    imbalance A B M (terminal A B i (1+η) (idle d)) (terminal A B i 0 (label i)) =
      mean M (idle d) - mean M (label i) - 2*η*(dot (idle d) (M (label i))).re := by
  have p : (dot (jump A B i (M (idle d))) (signal A B i i)).re =
      (dot (label i) (M (idle d))).re - mean M (idle d) := by
    rw [← dual,Complex.conj_re,jump_entry,Complex.sub_re,mean]
  have z (x y : Device d X → ℂ) : dot (-x) y = -dot x y := by simp [dot]
  have o (x : Device d X → ℂ) : dot x 0 = 0 := by simp [dot]
  rw [imbalance,on_terminal,on_terminal,junction,junction,idle_entry,label_empty,o,
    idle_jump,label_jump,z,jump_entry,mul_zero,zero_add,p,real_symmetric M h (idle d) (label i)]
  simp only [mean,Complex.add_re,Complex.neg_re,Complex.sub_re,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,
    Complex.one_im,Complex.add_im,Complex.sub_im,show (2:ℂ).re = 2 by norm_num,
    show (2:ℂ).im = 0 by norm_num]
  ring

theorem tag_form :
    mean M (tag η i) = η^2*mean M (idle d) + mean M (label i) +
      2*η*(dot (idle d) (M (label i))).re := by
  have f (x y z : Window d → ℂ) : dot (x+y) z = dot x z + dot y z := by
    rw [← dual,dot_add_r,map_add,dual,dual]
  rw [mean,as_sum,f,map_add,map_smul,dot_add_r,dot_add_r,dot_scale_l,dot_scale_l,dot_scale_r,
    dot_scale_r,Complex.conj_ofReal]
  simp only [mean,Complex.add_re,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,real_symmetric M h (idle d) (label i)]
  ring

end ClockNetwork.Apparatus
