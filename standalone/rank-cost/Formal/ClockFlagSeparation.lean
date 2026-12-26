import Formal.ClockFlagBinaryMeter
import Formal.ClockFlagCollapse

/-!
Optimize the change in probability of a binary answer
over every final-flag detector. Keep the hidden second
input and count the unfinished comparisons as well.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Flag
open Readout Resonance Register Offset

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

variable (A B : Family (ZMod d) X) (η : ℝ) (x z y : ZMod d)
variable {b : ℝ} (g : x ≠ z) (h : 0 ≤ b) (s : b ≤ 1)
variable {r : ℕ} [NeZero r]
def impact (b : ℝ) (Q : Meter r (Window d)) (k : ZMod r) :=
  observe Q η (prepare A B (Meter.ket x) (biased y b)) k -
  observe Q η (prepare A B (Meter.ket z) (biased y b)) k

include h s
theorem affine (Q : Meter r (Window d)) (k : ZMod r) :
    impact A B η x z y b Q k =
      b * (distribution Q η (x-y) k - distribution Q η (z-y) k) := by
  rw [impact,biased_report _ _ _ _ _ _ _ h s,biased_report _ _ _ _ _ _ _ h s]
  ring

include g
theorem absolute (Q : Meter r (Window d)) (k : ZMod r) :
    |impact A B η x z y b Q k| ≤ b*factor η/5 := by
  have ne : x-y ≠ z-y := fun t => g (sub_left_inj.mp t)
  rw [affine _ _ _ _ _ _ h s,abs_mul,abs_of_nonneg h,mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ h
  rw [abs_le]
  exact ⟨by linarith only [event_bound η _ _ Q k (Ne.symm ne)],event_bound η _ _ Q k ne⟩

theorem separation :
    IsGreatest {a : ℝ | ∃ Q : Meter 2 (Window d), |impact A B η x z y b Q 0| = a}
      (b*factor η/5) := by
  have ne : x-y ≠ z-y := fun t => g (sub_left_inj.mp t)
  refine ⟨⟨(binary η _ _ ne).detector,?_⟩,?_⟩
  · rw [affine _ _ _ _ _ _ h s,reads_binary,← mul_div_assoc]
    exact abs_of_nonneg (by have := factor_pos η; positivity)
  rintro _ ⟨Q,rfl⟩
  exact absolute _ _ _ _ _ _ g h s Q 0

end ClockNetwork.Flag
