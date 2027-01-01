import GowdyVolumeUVLog

/-! # From reciprocal steps to a two-sided limit

Rounding the reciprocal magnitude down changes the step, after scaling
by the cutoff, by exactly `1 - cutIndex h * |h|`. The square-root
modulus makes the error in the scaled amplitude tend to zero. No sign
condition on the amplitude or the limiting coefficient is required. -/
noncomputable section
namespace ADM.Gowdy.VolumeUVInterpolate
open Filter Set VolumeUV
open scoped Topology
set_option maxHeartbeats 620000

theorem cutIndex_top : Tendsto cutIndex (𝓝[≠] 0) atTop := by
  have h : Tendsto (fun x : ℝ => 1/|x|) (𝓝[≠] 0) atTop := by
    simp only [one_div]
    exact tendsto_inv_nhdsGT_zero.comp tendsto_abs_nhdsNE_zero
  exact tendsto_nat_floor_atTop.comp h

theorem cutIndex_ratio :
    Tendsto (fun h : ℝ => (cutIndex h : ℝ) * |h|) (𝓝[≠] 0) (𝓝 1) := by
  have hz : Tendsto (fun h : ℝ => |h|) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_abs_nhdsNE_zero.mono_right nhdsWithin_le_nhds
  have hl := (tendsto_const_nhds (x := (1:ℝ))).sub hz
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_mem_nhdsWithin] with h he
    have hp := abs_pos.mpr (mem_compl_singleton_iff.mp he)
    have ht : 1/|h| < (cutIndex h:ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [(div_lt_iff₀ hp).mp ht]
  · filter_upwards [eventually_mem_nhdsWithin] with h he
    have hp := abs_pos.mpr (mem_compl_singleton_iff.mp he)
    exact (le_div_iff₀ hp).mp (show (cutIndex h:ℝ) ≤ 1/|h| from Nat.floor_le (by positivity))

private def step (h : ℝ) : ℝ :=
  (if h < 0 then -1 else 1) / (cutIndex h:ℝ)

private theorem step_estimate :
    ∀ᶠ h : ℝ in 𝓝[≠] 0, |h| ≤ 1 ∧ |step h| ≤ 1 ∧
      (cutIndex h:ℝ) * |h - step h| = 1 - (cutIndex h:ℝ) * |h| := by
  filter_upwards [cutIndex_eventually] with h ht
  have hm : (1:ℝ) ≤ cutIndex h := by exact_mod_cast ht.1
  have hp : 0 < (cutIndex h:ℝ) := zero_lt_one.trans_le hm
  have he : 1 / (cutIndex h:ℝ) ≤ 1 := (div_le_iff₀ hp).mpr (by rw [one_mul]; exact hm)
  have ha : |step h| = 1/(cutIndex h:ℝ) := by
    rw [step, abs_div, abs_of_pos hp]
    split <;> simp
  have hd : |h - step h| = 1/(cutIndex h:ℝ) - |h| := by
    rw [step]
    split
    · rename_i hn
      have hx := ht.2.1
      rw [abs_of_neg hn] at hx
      rw [neg_div, abs_of_neg hn, abs_of_nonneg (by linarith only [hx])]
      ring
    · rename_i hn
      have hx := ht.2.1
      rw [abs_of_nonneg (le_of_not_gt hn)] at hx
      rw [abs_of_nonneg (le_of_not_gt hn), abs_of_nonpos (sub_nonpos.mpr hx), neg_sub]
  refine ⟨ht.2.1.trans he, ha.trans_le he, ?_⟩
  rw [hd, mul_sub, mul_div_cancel₀ _ hp.ne']

private theorem transfer {α : Type*} {l : Filter α} {w x y : α → ℝ} {J : ℝ}
    (hy : Tendsto (fun i => w i * (y i)^2) l (𝓝 J))
    (hd : Tendsto (fun i => w i * (x i - y i)^2) l (𝓝 0)) :
    Tendsto (fun i => w i * (x i)^2) l (𝓝 J) := by
  have hcross : Tendsto (fun i => w i * y i * (x i - y i)) l (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    have ht := (hy.mul hd).sqrt
    rw [mul_zero, Real.sqrt_zero] at ht
    apply ht.congr'
    refine Eventually.of_forall fun i => ?_
    dsimp only [Function.comp_apply]
    rw [show w i * y i ^ 2 * (w i * (x i - y i)^2) =
      (w i * y i * (x i - y i))^2 by ring, Real.sqrt_sq_eq_abs]
  have ht := (hy.add hd).add (hcross.const_mul 2)
  rw [mul_zero, add_zero, add_zero] at ht
  exact ht.congr' (Eventually.of_forall fun _ => by ring)

theorem extend {P : ℝ → ℝ} {J : ℝ}
    (hlim : ∀ σ : ℝ, |σ| = 1 →
      Tendsto (fun m : ℕ => (m:ℝ) * (P (σ/m))^2) atTop (𝓝 J))
    (hcont : ∃ C : ℝ, 0 ≤ C ∧ ∀ {a b : ℝ}, |a| ≤ 1 → |b| ≤ 1 →
      |P a - P b|^2 ≤ C * |a-b|) :
    Tendsto (fun h : ℝ => (P h)^2 / |h|) (𝓝[≠] 0) (𝓝 J) := by
  obtain ⟨C, _, hc⟩ := hcont
  have hs : Tendsto (fun h : ℝ => (cutIndex h:ℝ) * P (step h)^2) (𝓝[≠] 0) (𝓝 J) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [Metric.tendsto_nhds.mp ((hlim (-1) (by simp)).comp cutIndex_top) ε hε,
      Metric.tendsto_nhds.mp ((hlim 1 abs_one).comp cutIndex_top) ε hε] with h hn hp
    unfold step
    split
    · exact hn
    · exact hp
  have hd : Tendsto (fun h : ℝ => (cutIndex h:ℝ) * (P h - P (step h))^2)
      (𝓝[≠] 0) (𝓝 0) := by
    have hu := ((tendsto_const_nhds (x := (1:ℝ))).sub cutIndex_ratio).const_mul C
    rw [sub_self, mul_zero] at hu
    refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ hu
    filter_upwards [step_estimate] with h he
    have hb := mul_le_mul_of_nonneg_left (hc he.1 he.2.1) (Nat.cast_nonneg (cutIndex h) :
      (0:ℝ) ≤ cutIndex h)
    rw [sq_abs, mul_left_comm _ C, he.2.2] at hb
    exact hb
  have ht := (transfer hs hd).div cutIndex_ratio one_ne_zero
  rw [div_one] at ht
  apply ht.congr'
  filter_upwards [cutIndex_eventually] with h hh
  exact mul_div_mul_left _ _ (Nat.cast_pos.mpr hh.1 : 0 < (cutIndex h:ℝ)).ne'

#print axioms cutIndex_top
#print axioms cutIndex_ratio
#print axioms extend

end ADM.Gowdy.VolumeUVInterpolate
