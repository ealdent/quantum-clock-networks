import Formal.ClockReservoirScores

/-!
The loss in each game is the uniform fraction times
the unrestricted advantage, including partial visibility
and arbitrary bias of the second setting.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Reservoir
open Readout Resonance Register Offset Apparatus

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Flag
variable (n : ℕ) [NeZero n]
variable (η : ℝ) (x z y : ZMod d) {b : ℝ} (h : 0 ≤ b) (k : b ≤ 1)
variable (u : 0 ≤ η) (v : η ≤ 1)
variable (A B : Family (ZMod d) X)
include u v in
theorem ceiling_bound : Flag.ceiling d η ≤ 1 := by
  rw [← exact_reading,Flag.chance,div_le_iff₀ count_pos,one_mul]
  let Q := reader d η
  have a (i : ZMod d) : distribution Q η i i ≤ 1 := by
    rw [← Flag.total Q η i]
    exact single_le_sum (f:=distribution Q η i)
      (fun j _ => Flag.nonnegative Q η u v i j) (mem_univ i)
  exact (sum_le_sum (s:=univ) (fun i _ => a i)).trans_eq
    (by simp [ZMod.card])

include u v k h in
theorem advantage : Flag.optimum d η b - 1/d ≤ 1 := by
  have g := mul_le_mul_of_nonneg_left (ceiling_bound (d:=d) η u v) h
  have j : 0 ≤ b/d := div_nonneg h count_pos.le
  rw [Flag.optimum,sub_div]
  linarith only [g,k,j]

include h k in
theorem guess_loss :
    Flag.optimum d η b - Flag.guess (diluted n (reader d η)) η A B y b =
      error n d * (Flag.optimum d η b - 1/d) := by
  rw [guess_mix _ _ _ _ _ h k,attainable _ _ _ _ h k,error]
  ring

include u v h k in
theorem binary_bound : b*Flag.factor η/5 ≤ 1 := by
  have a : Flag.factor η ≤ 2 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [factor_sq];nlinarith
  linarith only [k,mul_le_mul_of_nonneg_left a h]

include h k in
theorem event_loss (Q : Meter 2 (Window d))
    (e : |impact A B η x z y b Q 0| = b*Flag.factor η/5) :
    b*Flag.factor η/5 - |impact A B η x z y b (diluted n Q) 0| =
      error n 2 * (b*Flag.factor η/5) := by
  rw [impact_mix _ _ _ _ _ _ _ _ h k,e,error]
  ring

end ClockNetwork.Reservoir
