import Formal.ClockEventRates

/-!
Forgetting the absolute labels and reporting the
difference is a valid postprocessing of any measurement
that passes every grouping. This yields a second bound
on simultaneous recovery of both inputs.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Event
open Readout Resonance Register Offset Universal Tolerance

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

variable (d2 : 2 ≤ d) (L : Model d X Y) (r : Y → ℂ) (h : weight r = 1)
variable (M : Choice d → Operator (Space d X × Y)) (ε : ℝ) (b : 0 ≤ ε)

def preimage (S : Finset (ZMod d)) := univ.filter (fun q : Choice d => lag q ∈ S)
def forgetPair (i : ZMod d) := ∑ q ∈ preimage {i}, M q

omit [Fintype X] [Fintype Y] in
theorem regroup (S : Finset (ZMod d)) :
    ∑ i ∈ S, forgetPair M i = ∑ q ∈ preimage S, M q := by
  simp only [forgetPair,preimage,sum_filter,mem_singleton]
  rw [sum_comm]
  simp only [sum_ite_eq]

theorem forget_valid (m : grouped L M ε) : lagTest L (forgetPair M) ε := by
  have z : preimage (univ:Finset (ZMod d)) = univ := by simp [preimage]
  exact ⟨by rw [regroup,z,m.1],fun S => by rw [regroup]; exact m.2 _⟩

include h in
theorem forget_score (m : grouped L M ε) :
    success L r M ≤ score L r (forgetPair M) := by
  refine div_le_div_of_nonneg_right (sum_le_sum fun q _ => ?_) (sq_nonneg _)
  exact yes_rate L r h M ε m.2 q (preimage {lag q}) q (by simp [preimage])

include h d2 b in
theorem pair_bound_by_lag (m : grouped L M ε) :
    success L r M ≤ top L ε (d/2) :=
  (forget_score L r h M ε m).trans
    ((best d2 L r h ε b).2 ⟨_,forget_valid L M ε m,rfl⟩)

end ClockNetwork.Event
