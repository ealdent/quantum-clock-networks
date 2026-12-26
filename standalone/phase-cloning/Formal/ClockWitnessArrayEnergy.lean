import Formal.ClockWitnessArray

/-!
The third bank uses the ordinary rising ladder, with no
extra interaction. Each populated entry has exactly the
same total energy, for all choices of the amplitudes.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Witness
open Readout Resonance Register

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

variable {A B : Family (ZMod d) X} {C : Family (ZMod d) Y} (v : ZMod d → ℝ)
variable {F : Operator (X × X)} {H : Operator Y} {E δ : ℝ}

theorem strip_energy (g : ∀ z, Eigen H (level δ z) (C.vec z)) (i j : ZMod d) :
    Eigen H (level δ (center d) - shift i j * δ) (strip C v i j) := by
  rw [strip]
  split
  next h =>
    have z := majority_shift (i-j) i h
    rw [sub_sub_cancel] at z
    have r : level δ (center d) - shift i j * δ = level δ (translate (i-j)) := by
      rw [level,level,translated,center_val,z];ring
    rw [r,Eigen,map_smul,show H (C.vec _) = _ from g _,smul_comm]
  simp [Eigen]

theorem array_energy (f : Ladder F A B E δ)
    (g : ∀ z, Eigen H (level δ z) (C.vec z)) :
    Eigen (joined F H) (E + level δ (center d)) (array A B C v) := by
  rw [← error_zero,array,sum_error _ _ _ _ _ _ f]
  refine sum_eq_zero fun z _ => (error_zero ..).mpr ?_
  rw [add_sub_add_left_eq_sub]
  exact strip_energy v g _ _

end ClockNetwork.Witness
