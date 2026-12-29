import GowdyRenormMeanPath
import GowdyRenormIntegralPair

/-!
# Area increments of the pair-creation coefficients

The accumulated coefficients add on adjacent intervals. For positive
endpoints the sum of their squares is continuous in the final area.
-/
noncomputable section
namespace ADM.Gowdy.Renorm
open Set Filter MeasureTheory
open UV (freq freq_pos freq_ge)
open scoped Topology Interval
set_option maxHeartbeats 840000

variable {k s t a b r L : ℝ}

def pairPower (s a b : ℝ) := ∑' n, ‖(integrated (freq n) s a b).pair‖^2

theorem integrated_pair_add (hk : 0 < k) (s : ℝ) (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    (integrated k s a b).pair + (integrated k s b t).pair = (integrated k s a t).pair := by
  rw [integrated_pair hk s ha hb,integrated_pair hk s hb ht,integrated_pair hk s ha ht]
  exact intervalIntegral.integral_add_adjacent_intervals
    (pair_integrable hk s ha hb) (pair_integrable hk s hb ht)

theorem integrated_pair_deriv (hk : 0 < k) (s : ℝ) (ha : 0 < a) (ht : 0 < t) :
    HasDerivAt (fun u => (integrated k s a u).pair) (raw k s t).pair t := by
  refine (primitive_deriv (f := fun u => (raw k s u).pair)
    (fun _ hu => pair_continuous hk s hu) ha ht).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ht] with u hu
  exact integrated_pair hk s ha hu

theorem integrated_pair_bound (hk : 1 ≤ k) (hr : 0 < r) (hs : r ≤ s)
    (ha : r ≤ a) (hb : r ≤ b) (hL : |b-a| ≤ L) :
    ‖(integrated k s a b).pair‖^2 ≤ pairBound r L ^ 2 / k^2 := by
  rw [← div_pow]
  have hp := zero_lt_one.trans_le hk
  have h₁ := B_nonneg r
  have h₂ := S_pos r
  have h₃ : 0 ≤ slowBound r := by unfold slowBound; positivity
  apply pow_le_pow_left₀ (norm_nonneg _)
  apply (integrated_pair_uniform hk hr hs ha hb).trans
  unfold pairBound
  gcongr

theorem pairPower_continuous (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) :
    ContinuousAt (pairPower s a) t := by
  let r := min s (min a (t/2))
  have hr : 0 < r := lt_min hs (lt_min ha (half_pos ht))
  have hrs : r ≤ s := min_le_left _ _
  have hra : r ≤ a := (min_le_right _ _).trans (min_le_left _ _)
  have hrt : r < t := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self ht)
  have h : ContinuousOn (pairPower s a) (Ioo r (t+1)) := by
    unfold pairPower
    refine continuousOn_tsum (fun n u hu => ?_)
      (summable_inv_sq (pairBound r (t+1+a) ^ 2)) (fun n u hu => ?_)
    · have hp := hr.trans hu.1
      exact ((integrated_pair_deriv (freq_pos n) s ha hp).continuousAt.norm.pow 2).continuousWithinAt
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact integrated_pair_bound (freq_ge n) hr hrs hra hu.1.le
        (abs_le.mpr ⟨by linarith [hu.1],by linarith [hu.2]⟩)
  exact h.continuousAt (Ioo_mem_nhds hrt (by linarith))

theorem pairPower_self (s a : ℝ) : pairPower s a a = 0 := by
  have he (n : ℕ) : (integrated (freq n) s a a).pair = 0 := by
    apply Complex.ext <;> simp [integrated,Form.integral,Form.pair]
  simp [pairPower,he]

theorem pairPower_small (hs : 0 < s) (ht : 0 < t) :
    Tendsto (pairPower s t) (𝓝 t) (𝓝 0) := by
  simpa only [pairPower_self] using (pairPower_continuous hs ht ht).tendsto

#print axioms integrated_pair_add
#print axioms integrated_pair_deriv
#print axioms integrated_pair_bound
#print axioms pairPower_continuous
#print axioms pairPower_self
#print axioms pairPower_small
end ADM.Gowdy.Renorm
