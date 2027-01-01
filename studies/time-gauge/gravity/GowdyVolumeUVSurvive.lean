import Mathlib.Analysis.PSeries

/-! # Survival probability and first-order loss

For nonnegative mode contributions with sum S, a product of factors
(1 + y)⁻¹ has loss between S/(1 + S) and S. The error after replacing
the full loss by the sum therefore disappears at first order whenever
the scaled sum has a finite limit.
-/

noncomputable section
namespace ADM.Gowdy.VolumeUVSurvive
open Filter Set
open scoped Topology
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

theorem finite_bounds {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (N : ℕ) :
    1 - (∑ n ∈ Finset.range N, f n) ≤ ∏ n ∈ Finset.range N, (1 + f n)⁻¹ ∧
    (∏ n ∈ Finset.range N, (1 + f n)⁻¹) ≤ (1 + ∑ n ∈ Finset.range N, f n)⁻¹ := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ,Finset.sum_range_succ]
    have hs : 0 ≤ ∑ i ∈ Finset.range n, f i := Finset.sum_nonneg fun i _ => hf i
    have hn := hf n
    have hp : 0 < 1 + f n := by positivity
    constructor
    · refine (le_mul_inv_iff₀ hp).mpr (le_trans ?_ ih.1)
      nlinarith only [mul_nonneg hs hn,sq_nonneg (f n)]
    · refine (mul_le_mul_of_nonneg_right ih.2 (inv_nonneg.mpr hp.le)).trans ?_
      rw [← mul_inv]
      apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
      nlinarith only [mul_nonneg hs hn]

theorem limit_bounds {f : ℕ → ℝ} {p : ℝ} (hf : ∀ n, 0 ≤ f n) (hs : Summable f)
    (hp : Tendsto (fun N => ∏ n ∈ Finset.range N, (1 + f n)⁻¹) atTop (𝓝 p)) :
    1 - (∑' n, f n) ≤ p ∧ p ≤ (1 + ∑' n, f n)⁻¹ := by
  have ht := hs.hasSum.tendsto_sum_nat
  have h₀ : 0 < 1 + ∑' n, f n := add_pos_of_pos_of_nonneg zero_lt_one (tsum_nonneg hf)
  exact ⟨le_of_tendsto_of_tendsto' (tendsto_const_nhds.sub ht) hp
      (fun N => (finite_bounds hf N).1),
    le_of_tendsto_of_tendsto' hp ((tendsto_const_nhds.add ht).inv₀ h₀.ne')
      (fun N => (finite_bounds hf N).2)⟩

theorem loss_bounds {f : ℕ → ℝ} {p : ℝ} (hf : ∀ n, 0 ≤ f n) (hs : Summable f)
    (hp : Tendsto (fun N => ∏ n ∈ Finset.range N, (1 + f n)⁻¹) atTop (𝓝 p)) :
    (∑' n, f n)/(1 + ∑' n, f n) ≤ 1 - p ∧ 1 - p ≤ (∑' n, f n) := by
  obtain ⟨hl,hu⟩ := limit_bounds hf hs hp
  have h₀ : 0 < 1 + ∑' n, f n := add_pos_of_pos_of_nonneg zero_lt_one (tsum_nonneg hf)
  refine ⟨?_,by linarith only [hl]⟩
  refine le_trans ?_ (sub_le_sub_left hu 1)
  rw [← one_div]
  field_simp
  linarith

theorem loss {y : ℕ → ℕ → ℝ} {x : ℕ → ℝ} {J : ℝ}
    (hy : ∀ᶠ m in atTop, (∀ n, 0 ≤ y m n) ∧ Summable (y m))
    (hx : ∀ᶠ m in atTop,
      Tendsto (fun N => ∏ n ∈ Finset.range N, (1 + y m n)⁻¹) atTop (𝓝 (x m)))
    (hlim : Tendsto (fun m : ℕ => (m:ℝ) * ∑' n, y m n) atTop (𝓝 J)) :
    Tendsto (fun m : ℕ => (m:ℝ) * (1 - x m)) atTop (𝓝 J) := by
  have hs : Tendsto (fun m => ∑' n, y m n) atTop (𝓝 0) := by
    refine (hlim.div_atTop tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
    exact mul_div_cancel_left₀ _ (Nat.cast_pos.mpr hm).ne'
  have hl : Tendsto (fun m : ℕ => (m:ℝ) * ((∑' n, y m n)/(1 + ∑' n, y m n))) atTop (𝓝 J) := by
    simpa only [add_zero,div_one,← mul_div_assoc] using
      hlim.div ((tendsto_const_nhds (x := (1:ℝ))).add hs) (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hlim ?_ ?_
  · filter_upwards [hy,hx] with m hm h
    exact mul_le_mul_of_nonneg_left (loss_bounds hm.1 hm.2 h).1 (Nat.cast_nonneg _)
  · filter_upwards [hy,hx] with m hm h
    exact mul_le_mul_of_nonneg_left (loss_bounds hm.1 hm.2 h).2 (Nat.cast_nonneg _)

#print axioms finite_bounds
#print axioms limit_bounds
#print axioms loss_bounds
#print axioms loss

end ADM.Gowdy.VolumeUVSurvive
