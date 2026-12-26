import Formal.ClockFlagVisibility

/-!
The reduced state of the observer is a common idle part
plus one unnormalized vector. The probabilities account
for every trial and every last-flag measurement outcome.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Flag
open Readout Resonance Register Offset

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

variable {r : ℕ} [NeZero r] (Q : Meter r (Window d)) (η : ℝ)
def distribution (j : ZMod d) (k : ZMod r) :=
  ((4-η^2)*expect Q k (idle d) + expect Q k (tag η j))/5

def observe (u : Space d X → ℂ) (k : ZMod r) := localSum (noisy Q k η) u

theorem tag_mass (j : ZMod d) : weight (tag η j) = 1+η^2 := by
  apply Complex.ofReal_injective
  rw [← dot_self,tag_dot,if_pos rfl,Complex.ofReal_add,Complex.ofReal_one,add_comm]

theorem total (j : ZMod d) : ∑ k, distribution Q η j k = 1 := by
  simp only [distribution,expect,← sum_div,sum_add_distrib,← mul_sum,← Complex.re_sum,
    Q.total,dot_self,Complex.ofReal_re,idle_unit,tag_mass]
  ring

theorem nonnegative (h : 0 ≤ η) (m : η ≤ 1) (j : ZMod d) (k : ZMod r) : 0 ≤ distribution Q η j k := by
  unfold distribution expect
  exact div_nonneg (add_nonneg (mul_nonneg (by nlinarith) (Q.nonneg ..)) (Q.nonneg ..))
    (by norm_num)

theorem of_mean (j : ZMod d) (k : ZMod r) :
    recordMean (noisy Q k η) j = distribution Q η j k := by
  rw [recordMean,noisy_idle,noisy_tag,distribution]
  ring

variable (A B : Family (ZMod d) X)
theorem pointer (x : ZMod d) (ψ : Source d) (k : ZMod r) :
    observe Q η (prepare A B (Meter.ket x) ψ) k =
      ∑ y, Complex.normSq (ψ y)*distribution Q η (x-y) k := by
  rw [observe,input_trace _ _ _ (noisy_scaling Q k η)]
  simp only [of_mean]

theorem forced (x y : ZMod d) (k : ZMod r) :
    observe Q η (prepare A B (Meter.ket x) (Meter.ket y)) k = distribution Q η (x-y) k := by
  rw [observe,two_dials _ _ _ (noisy_scaling Q k η),of_mean]

end ClockNetwork.Flag
