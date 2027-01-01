import GowdySingleCost

/-! # Expected-resource lower bounds whenever a finite mean exists -/
noncomputable section
namespace ADM.Gowdy.Single
open MeasureTheory Weyl Physical Product Filter UV Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200

open Operator.Spectrum Operator.Spectrum.Occupation
open scoped Classical

namespace Resolves
variable {ι : Type*} {L : Filter ι} [L.NeBot] {K : Set Point} {x : ι → fixed} {T : ι → Reader}
  (h : Resolves L K x T) (hi : K.Infinite)
include h hi

/-- Any diagonal cost bounded below with finite sublevels must have
unbounded mean. A missing summability hypothesis is not silently replaced
by Lean's value for a non-summable infinite sum. -/
theorem proper_mean {J : Type*} (b : HilbertBasis J ℂ (↥fixed))
    (cost : J → ℝ) (m : ℝ) (hm : ∀ i, m ≤ cost i)
    (hf : ∀ R : ℝ, {i | cost i ≤ R}.Finite) (B : ℝ) :
    ∀ᶠ n in L, ∀ y : ℝ, HasSum (fun i => ‖⟪b i,x n⟫_ℂ‖^2 * cost i) y → B < y := by
  let R := max m B + 1
  have hr : m < R := (le_max_left m B).trans_lt (lt_add_one _)
  have hb : B < R := (le_max_right m B).trans_lt (lt_add_one _)
  let S := {i | cost i ≤ R}
  have ha := div_pos (sub_pos.mpr hb) (sub_pos.mpr hr)
  filter_upwards [h.normalized,(h.small_band hi b (hf R)).eventually (gt_mem_nhds ha)]
    with n hn he
  intro y hy
  have hs := (Coordinates.norm_sq b (x n)).mul_left R
  rw [hn,one_pow,mul_one] at hs
  have ht := (Coordinates.band_norm b S (x n)).mul_left (R-m)
  refine lt_of_lt_of_le ?_ (hasSum_le ?_ (hs.sub ht) hy)
  · change ‖Coordinates.band b S (x n)‖^2 < (R-B)/(R-m) at he
    rw [lt_div_iff₀ (sub_pos.mpr hr)] at he
    linarith only [he]
  intro i
  by_cases e : i ∈ S
  · rw [Set.indicator_of_mem e]
    nlinarith only [mul_le_mul_of_nonneg_left (hm i) (sq_nonneg ‖⟪b i,x n⟫_ℂ‖)]
  rw [Set.indicator_of_notMem e,mul_zero,sub_zero,mul_comm R]
  exact mul_le_mul_of_nonneg_left (le_of_not_ge e) (sq_nonneg _)

theorem expected_weight (B : ℝ) :
    ∀ᶠ n in L, ∀ y : ℝ, HasSum
      (fun w : Balanced => ‖⟪fixedBasis w,x n⟫_ℂ‖^2 * weight w.val) y → B < y := by
  refine h.proper_mean hi fixedBasis (fun w => weight w.val) 0 (fun _ => Nat.cast_nonneg _) ?_ B
  intro R
  exact (finite_weight ⌊R⌋₊).subset (fun w e => Nat.le_floor e)

variable {s a t : ℝ} (hs : 0 < s) (ha : 0 < a) (ht : 0 < t)

/-- On every fixed strict forward interval, the actual spectral first
moment goes to +∞ if finite. No graph-domain condition is required. -/
theorem expected_gamma (hat : a < t) (B : ℝ) :
    ∀ᶠ n in L, Integrable (fun r : ℝ => r) (measurement hs ha ht (x n)) →
      B < ∫ r : ℝ, r ∂measurement hs ha ht (x n) := by
  let A := accumulated hs ha ht
  let b := Spectrum.basis hs ha ht
  let d := Spectrum.reading hs ha ht
  have he : d = eigenvalue A := by simp only [d,Spectrum.reading,if_pos hat,A]
  have hm (w : Balanced) : edge A ≤ d w := by
    rw [he,eigenvalue,edge]
    refine div_le_div_of_nonneg_right (le_add_of_nonneg_right ?_) positive_period.le
    exact le_trans (mul_nonneg (sub_pos.mpr hat).le (Nat.cast_nonneg _))
      (excess_lower hs ha ht hat w.val)
  have hf (R : ℝ) : {w | d w ≤ R}.Finite := by
    rw [he]
    exact finite_sublevel hs ha ht hat R
  filter_upwards [h.proper_mean hi b d (edge A) hm hf B] with n hn
  intro hint
  have hu := (Coordinates.integrable_iff b d (x n) (f:=fun r => r) continuous_id).mp hint
  have hv : Summable (fun w => ‖⟪b w,x n⟫_ℂ‖^2 * d w) := by
    apply Summable.of_norm
    simpa only [norm_mul,Real.norm_of_nonneg (sq_nonneg _)] using hu
  change B < ∫ r : ℝ, r ∂Coordinates.law b d (x n)
  exact lt_of_lt_of_eq (hn _ hv.hasSum)
    (Coordinates.integral b d (x n) (f:=fun r => r) continuous_id hu).symm

end Resolves

#print axioms Resolves.expected_weight
#print axioms Resolves.expected_gamma

end ADM.Gowdy.Single
