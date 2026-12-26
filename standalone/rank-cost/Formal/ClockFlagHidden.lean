import Formal.ClockFlagRead

/-!
The hidden second dial masks every quadratic local test,
including measurements coherent across the comparison flag.
With a partial bias the observation is an affine mixture.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Flag
open Readout Resonance Register Offset

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

variable (A B : Family (ZMod d) X) {r : ℕ} [NeZero r] (Q : Meter r (Window d)) (η : ℝ)
theorem blind (f : (Window d → ℂ) → ℝ) (h : Quad f) (x : ZMod d) :
    localSum f (prepare A B (Meter.ket x) (Offset.flat d)) =
      (∑ j, recordMean f j)/d := by
  rw [input_trace A B f h]
  simp only [Offset.flat,amp_unit,← mul_sum,div_eq_inv_mul,mul_one]
  exact congrArg (fun y => (d:ℝ)⁻¹*y) (Equiv.sum_comp (Equiv.subLeft x) (recordMean f))

theorem uniform_hidden (x z : ZMod d) (k : ZMod r) :
    observe Q η (prepare A B (Meter.ket x) (Offset.flat d)) k =
      observe Q η (prepare A B (Meter.ket z) (Offset.flat d)) k := by
  simp only [observe,blind A B _ (noisy_scaling Q k η)]

def background (k : ZMod r) := (∑ j, distribution Q η j k)/d

theorem normalized : ∑ k, background Q η k = 1 := by
  have w : (d:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  unfold background
  rw [← sum_div,sum_comm]
  simp [total,ZMod.card,w]

theorem biased_report (x y : ZMod d) (k : ZMod r) {b : ℝ} (h : 0 ≤ b) (s : b ≤ 1) :
    observe Q η (prepare A B (Meter.ket x) (biased y b)) k =
      (1-b)*background Q η k + b*distribution Q η (x-y) k := by
  rw [pointer]
  simp only [spike_sq y h s,spike,add_mul,sum_add_distrib,← mul_sum,ite_mul,zero_mul,
    sum_ite_eq,mem_univ,if_true]
  have e : (∑ j, distribution Q η (x-j) k) = ∑ j, distribution Q η j k :=
    Equiv.sum_comp (Equiv.subLeft x) (fun j => distribution Q η j k)
  rw [e,background]
  ring

end ClockNetwork.Flag
