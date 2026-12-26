import Formal.ClockWitnessRobust

/-!
The zero component is precisely the probability that
a test for the original pair state accepts the banks.
The memory is ignored, with no postselection.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Witness
open Readout Resonance Register

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

variable (A B : Family (ZMod d) X) (u : (X × X) × Y → ℂ)

omit [Fintype Y] in
theorem shared_row (y : Y) :
    change (tags A B u) 0 y = dot (shared A B) (slice u y) := by
  rw [readback,shared,left_sum,Pi.smul_apply,smul_eq_mul,sum_apply,mul_sum]
  exact sum_congr rfl fun i _ => by rw [entries,sub_zero,amp_real];rfl

theorem overlap :
    componentMass A B u 0 = ∑ y, Complex.normSq (dot (shared A B) (slice u y)) := by
  simp only [componentMass,weight,shared_row]

end ClockNetwork.Witness
