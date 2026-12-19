import Formal.ClockWitnessSupportLine
import Formal.ClockWitnessBanks

/-!
A sharp comparison at every point of the explicit curve.
Regardless of the dimension, Hamiltonian and readout of the
extra memory, one cannot get a higher score at the same width.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Witness
open Readout Resonance Register

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

variable {F : Operator (X × X)} {A B : Family (ZMod d) X} {E δ a : ℝ}
variable (f : Ladder F A B E δ) (h : 0 ≤ a) (hd : 1 < d)
variable (H : Operator Y) (Q : Meter d Y)

def budget (d : ℕ) [NeZero d] (δ a : ℝ) := δ^2 * penalty (record d a)

include f h hd
theorem limited (p : δ ≠ 0) (u : (X × X) × Y → ℂ)
    (n : weight u = 1) (z : success A B u = 1) (r : ℝ)
    (k : error (joined F H) r u ≤ budget d δ a) :
    guess A Q u ≤ score (pointer d).detector (record d a) := by
  obtain ⟨w,rfl⟩ := (agrees_iff _ _ _ hd).mp (z.trans n.symm)
  have b := cost_bound f H (r-E) w
  rw [add_sub_cancel] at b
  have c := le_of_mul_le_mul_left (b.trans k) (sq_pos_of_ne_zero p)
  rw [state_mass] at n
  rw [guess_score,on_line a h]
  have g := support_line a h Q w
  rw [n] at g
  exact g.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left c h)) (intercept_pos a h).le)

omit h hd in
theorem free_memory (w : Tags d Y) :
    error (joined F 0) E (state A B w) = δ^2 * penalty w := by
  have k := variance _ _ _ _ _ f 0 0 w
  have z : memoryError 0 0 w = 0 := by simp [memoryError,error,miss,weight]
  rw [add_zero,z,zero_add] at k
  exact k

theorem realizes :
    let u := state A B (record d a)
    weight u = 1 ∧ success A B u = 1 ∧
    guess A (pointer d).detector u = score (pointer d).detector (record d a) ∧
    error (joined F 0) E u = budget d δ a := by
  dsimp only
  rw [state_mass,success_state A B hd,unit_record a h,guess_score,free_memory f]
  exact ⟨rfl,rfl,rfl,rfl⟩

end ClockNetwork.Witness
