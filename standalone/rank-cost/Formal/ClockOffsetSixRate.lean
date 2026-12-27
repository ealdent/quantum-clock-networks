import Formal.ClockOffsetSixTable

/-!
Pair the row inequalities with the true positive
eigenvector. Symmetry moves the action to that vector.
At six sites the Fourier pin is exactly one.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Offset
open Readout Resonance Register

open Token Circle
variable {n : ℕ} [NeZero n] [Fact (2 < n)]

theorem enclosure (f : Shape n → ℝ) (l u : ℝ)
    (v : ∀ i, 0 < f i ∧ l*f i ≤ action 1 f i ∧ action 1 f i ≤ u*f i) :
    l ≤ Resonance.rate n 1 ∧ Resonance.rate n 1 ≤ u := by
  let w := Resonance.profile n 1
  have g (i : Shape n) : 0 < w i := Resonance.positive 1 i
  have h : 0 < ∑ i, w i*f i := sum_pos (fun i _ => mul_pos (g i) (v i).1) univ_nonempty
  have k : (∑ i, w i * action 1 f i) = Resonance.rate n 1 * ∑ i, w i*f i := by
    rw [← symmetric_action,mul_sum]
    exact sum_congr rfl fun i _ => by rw [show action 1 w i = _ from profile_eq 1 i,mul_assoc]
  constructor
  · apply le_of_mul_le_mul_right _ h
    rw [← k,mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (v i).2.1 (g i).le
  apply le_of_mul_le_mul_right _ h
  rw [← k,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm u]
  exact mul_le_mul_of_nonneg_left (v i).2.2 (g i).le

local instance : Fact (2 < 6) := ⟨by decide⟩

theorem six_rate :
    24360395953998750/10^18 ≤ spacing 6 ∧ spacing 6 ≤ 24360395953998751/10^18 := by
  have b : baseRate 6 = 1 := by norm_num [baseRate,Real.sin_pi_div_six]
  rw [spacing,b]
  apply enclosure (lifted sixVector)
  intro i
  obtain ⟨p,rfl⟩ := (layout 6).surjective i
  change 0 < lifted sixVector (tile p) ∧ _ * lifted sixVector (tile p) ≤
    action 1 (lifted sixVector) (tile p) ∧ action 1 (lifted sixVector) (tile p) ≤
    _ * lifted sixVector (tile p)
  rw [at_tile,step_tile]
  obtain ⟨a,c,d⟩ := six_rows p
  refine ⟨by exact_mod_cast a,?_,?_⟩
  · rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm _ ((10:ℝ)^18)]
    exact_mod_cast c
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm _ ((10:ℝ)^18)]
  exact_mod_cast d

end ClockNetwork.Offset
