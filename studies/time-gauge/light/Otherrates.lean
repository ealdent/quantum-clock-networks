import Ownpace

/- **Which waves are clocks.** `Ownpace` changes the rates of all waves together. Here each wave can get a rate of its own. `other_rates` compares what is found along the two courses after the same time, exactly: the difference is counted by the numbers of quanta alone. So a wrong rate of a wave shows as far as the number of its quanta is not sharp. If the number is sharp, every rate gives the same states, up to the phase (`no_clock`). Such a wave shows no time. -/
namespace Otherrates
open MeasureTheory Filter Topology
open OneTime (turn turn_norm turn_add)
open Waveclocks (energy)
open Portrait (area)
open Askall (amp)
open Asklight (seen seen_sum seen_norm)
open Lightclock (turned amp_turned)

variable {κ : Type*} [Fintype κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {Φ : (κ →₀ ℕ) → W}

omit [CompleteSpace W] in
/-- To let the light go on is to turn each part of the state. -/
theorem seen_turned (Φ : (κ →₀ ℕ) → W) (f : κ → ℝ) (t : ℝ) (z : κ → ℂ) : seen Φ (turned f t z) = seen (fun n => turn (energy f n * t) • Φ n) z := by
  unfold seen
  refine tsum_congr fun n => ?_
  rw [amp_turned, smul_smul, mul_comm]

/-- **Two courses, compared exactly.** The waves have the rates `f` in one course and `f'` in the other, and the phase can turn with any number `c`. After the time `t` the mean square of the difference between what is found is a sum over the patterns `n` of quanta. It contains only the energies of the patterns by the two rates. -/
theorem other_rates (hΦ : Summable fun n => ‖Φ n‖ ^ 2) (f f' : κ → ℝ) (c t : ℝ) :
    ∫ z, ‖seen Φ (turned f' t z) - turn (c * t) • seen Φ (turned f t z)‖ ^ 2 ∂(area κ) = ∑' n, ‖turn ((energy f' n - energy f n - c) * t) - 1‖ ^ 2 * ‖Φ n‖ ^ 2 := by
  have size : ∀ (a : ℝ) (w : W), ‖turn a • w‖ = ‖w‖ := fun a w => by rw [norm_smul, turn_norm, one_mul]
  have s1 : Summable fun n => ‖turn (energy f' n * t) • Φ n‖ ^ 2 := by simpa only [size] using hΦ
  have s2 : Summable fun n => ‖turn (energy f n * t) • Φ n‖ ^ 2 := by simpa only [size] using hΦ
  have each : ∀ n, ‖turn (energy f' n * t) • Φ n - turn (c * t) • turn (energy f n * t) • Φ n‖ = ‖turn ((energy f' n - energy f n - c) * t) - 1‖ * ‖Φ n‖ := fun n => by
    have e : turn (energy f' n * t) • Φ n - turn (c * t) • turn (energy f n * t) • Φ n = (turn (c * t + energy f n * t) * (turn ((energy f' n - energy f n - c) * t) - 1)) • Φ n := by
      rw [mul_sub, ← turn_add, mul_one, sub_smul, smul_smul, ← turn_add]
      congr 3
      all_goals ring
    rw [e, norm_smul, norm_mul, turn_norm, one_mul]
  have s3 : Summable fun n => ‖turn (energy f' n * t) • Φ n - turn (c * t) • turn (energy f n * t) • Φ n‖ ^ 2 := by
    refine (hΦ.mul_left 4).of_nonneg_of_le (fun _ => sq_nonneg _) fun n => ?_
    rw [each, mul_pow]
    have two : ‖turn ((energy f' n - energy f n - c) * t) - 1‖ ≤ 2 := (norm_sub_le _ _).trans_eq (by rw [turn_norm, norm_one]; norm_num)
    exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (norm_nonneg _) two 2).trans_eq (by norm_num)) (sq_nonneg _)
  have point : ∀ z, seen Φ (turned f' t z) - turn (c * t) • seen Φ (turned f t z) = seen (fun n => turn (energy f' n * t) • Φ n - turn (c * t) • turn (energy f n * t) • Φ n) z := fun z => by
    rw [seen_turned Φ, seen_turned Φ]
    have a := (seen_sum s1 z).sub ((seen_sum s2 z).const_smul (turn (c * t)))
    have e : (fun n => amp n z • turn (energy f' n * t) • Φ n - turn (c * t) • amp n z • turn (energy f n * t) • Φ n) = fun n => amp n z • (turn (energy f' n * t) • Φ n - turn (c * t) • turn (energy f n * t) • Φ n) := funext fun n => by rw [smul_sub, smul_comm (turn (c * t)) (amp n z)]
    rw [e] at a
    exact a.unique (seen_sum s3 z)
  simp only [point]
  classical
  exact (seen_norm s3).2.trans (tsum_congr fun n => by rw [each, mul_pow])

omit [CompleteSpace W] in
/-- **A wave with a sharp number of quanta is no clock.** Suppose the two rates differ only for waves whose numbers of quanta are sharp in the state: the energies by the two rates differ by the same number `c` for all patterns that occur. Then what is found is the same at every time, up to the phase, whichever rates one takes. -/
theorem no_clock (Φ : (κ →₀ ℕ) → W) (f f' : κ → ℝ) {c : ℝ} (sharp : ∀ n, Φ n ≠ 0 → energy f' n - energy f n = c) (t : ℝ) (z : κ → ℂ) : seen Φ (turned f' t z) = turn (c * t) • seen Φ (turned f t z) := by
  rw [seen_turned Φ, seen_turned Φ]
  unfold seen
  rw [← tsum_const_smul'']
  refine tsum_congr fun n => ?_
  beta_reduce
  by_cases n0 : Φ n = 0
  · simp only [n0, smul_zero]
  · rw [smul_smul, smul_smul, smul_smul]
    congr 1
    rw [show energy f' n * t = c * t + energy f n * t by rw [← sharp n n0]; ring, turn_add]
    ring

#print axioms seen_turned
#print axioms other_rates
#print axioms no_clock
end Otherrates
