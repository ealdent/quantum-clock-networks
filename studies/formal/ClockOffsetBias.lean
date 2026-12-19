import Formal.ClockOffsetResult

/-!
The second dial can range continuously from a known
label to a uniform distribution. Use a pure state with
nonnegative amplitudes to make that entire family.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Offset
open Readout Resonance Register

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

def spike (y : ZMod d) (b : ℝ) (z : ZMod d) : ℝ := (1-b)/d + if y=z then b else 0
def biased (y : ZMod d) (b : ℝ) : Source d := fun z => Real.sqrt (spike y b z)
variable (y : ZMod d) {b : ℝ} (h : 0 ≤ b) (k : b ≤ 1)
include h k

omit [NeZero d] in
theorem spike_sq (z : ZMod d) : Complex.normSq (biased y b z) = spike y b z := by
  have a : 0 ≤ spike y b z := by
    rw [spike]
    exact add_nonneg (div_nonneg (sub_nonneg.mpr k) (by positivity))
      (by split <;> first | assumption | exact le_rfl)
  rw [biased,Complex.normSq_ofReal,← sq,Real.sq_sqrt a]

theorem biased_unit : weight (biased y b) = 1 := by
  have e : (d:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  simp only [weight,spike_sq y h k,spike,sum_add_distrib,sum_const,card_univ,ZMod.card,
    nsmul_eq_mul]
  simp
  field_simp
  ring

variable (A B : Family (ZMod d) X)
theorem bias_law (x m : ZMod d) :
    receipt (prepare A B (Meter.ket x) (biased y b)) m =
      ((1-b)/d + if x-y=m then b else 0)/5 := by
  rw [only_pointer,spike_sq y h k,spike]
  have e : y=x-m ↔ x-y=m := by rw [eq_sub_iff_add_eq,sub_eq_iff_eq_add,add_comm,eq_comm]
  simp only [e]

end ClockNetwork.Offset
