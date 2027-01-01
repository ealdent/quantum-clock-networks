import GowdyVolumeUVFirst
import GowdyVolumeUVRiemann
import GowdyVolumeUVOdeBase
import GowdyVolumeUVPhaseBound

/-! # Yield of the exact pair on the short-time frequency scale

The first-order approximation controls each fixed block of scaled
frequencies. The inverse-square bound controls the omitted modes
uniformly in the time step, for either time direction.
-/
noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter
open scoped Topology
set_option maxHeartbeats 650000

/-- Expected number of pairs in mode `n` after log-area step `b`. -/
def yieldAt (c b : ℝ) (n : ℕ) : ℝ := ‖(solve (c*((n:ℝ)+1)) 0).v b‖^2

theorem yield_nonneg (c b : ℝ) (n : ℕ) : 0 ≤ yieldAt c b n := sq_nonneg _

theorem yield_le {c b : ℝ} (hc : c ≠ 0) (hb : |b| ≤ 1) (n : ℕ) :
    yieldAt c b n ≤ (Phase.firstBound 1 ^ 2 / c ^ 2) / ((n:ℝ)+1)^2 := by
  have h := Phase.fast_estimate (solve (c*((n:ℝ)+1)) 0)
    (mul_ne_zero hc (by positivity)) (by norm_num) hb
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq ?_
  rw [div_pow, sq_abs, mul_pow, div_div]

theorem yield_summable {c b : ℝ} (hc : c ≠ 0) (hb : |b| ≤ 1) :
    Summable (yieldAt c b) := by
  refine VolumeUVRiemann.summable (B := Phase.firstBound 1 ^ 2 / c ^ 2) fun n => ?_
  rw [abs_of_nonneg (yield_nonneg _ _ _)]
  exact yield_le hc hb n

private theorem scaled_time {σ : ℝ} (hs : |σ|=1) {m : ℕ} (hm : 0 < m) :
    |σ/(m:ℝ)| = 1/m ∧ |σ/(m:ℝ)| ≤ 1 := by
  rw [abs_div, hs, abs_of_nonneg (Nat.cast_nonneg _)]
  exact ⟨rfl, (div_le_one (by positivity)).mpr (by exact_mod_cast hm)⟩

/-- Uniform error on the first `L*m` modes after multiplying the yield by `m²`. -/
theorem yield_local (c : ℝ) {σ : ℝ} (hs : |σ| = 1) (L : ℕ) :
    ∃ C : ℝ, ∀ m : ℕ, 0 < m → ∀ n : ℕ, n < L*m →
      |(m:ℝ)^2 * yieldAt c (σ/m) n - ‖profile ((c*σ)*(((n:ℝ)+1)/m))‖^2| ≤ C/m := by
  refine ⟨(Real.exp 2 + 1/2) * Real.exp 2 * (1+|c| * L), ?_⟩
  intro m hm n hn
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  obtain ⟨he,hb⟩ := scaled_time hs hm
  let w := c*((n:ℝ)+1)
  let b := σ/(m:ℝ)
  have hbq : (m:ℝ)^2 * b^2 = 1 := by
    rw [← sq_abs b, show |b| = 1/m from he]
    field_simp
  have hscale : w*b = (c*σ)*(((n:ℝ)+1)/m) := by unfold w b; ring
  have hw : |w*b| ≤ |c| * L := by
    rw [hscale, abs_mul, abs_mul, hs, mul_one,
      abs_of_nonneg (by positivity : 0 ≤ ((n:ℝ)+1)/m)]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hp).mpr
      (by exact_mod_cast Nat.succ_le_of_lt hn)) (abs_nonneg _)
  rw [← hscale]
  calc
    _ = (m:ℝ)^2 * |yieldAt c b n - b^2 * ‖profile (w*b)‖^2| := by
      have hh := congrArg abs (show (m:ℝ)^2 * (yieldAt c b n - b^2 * ‖profile (w*b)‖^2) =
          (m:ℝ)^2 * yieldAt c b n - ‖profile (w*b)‖^2 by
        rw [mul_sub, ← mul_assoc, hbq, one_mul])
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)] at hh
      exact hh.symm
    _ ≤ (m:ℝ)^2 * ((Real.exp 2 + 1/2) * Real.exp 2 * (1+|c| * L) * |b|^3) := by
      refine mul_le_mul_of_nonneg_left (((solve w 0).profile_sq_bound hb).trans ?_) (sq_nonneg _)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl hw) (by positivity)) (by positivity)
    _ = _ := by
      rw [show |b| = 1/m from he]
      field_simp

/-- Both the limiting half-line integral and the normalized total yield exist,
and they have the same strictly positive value. -/
theorem yield_exists {c σ : ℝ} (hc : c ≠ 0) (hs : |σ| = 1) :
    ∃ J : ℝ, 0 < J ∧
      Tendsto (fun L : ℕ => ∫ s in (0:ℝ)..(L:ℝ), ‖profile ((c*σ)*s)‖^2) atTop (𝓝 J) ∧
      Tendsto (fun m : ℕ => (m:ℝ) * ∑' n, yieldAt c (σ/m) n) atTop (𝓝 J) := by
  let f (s : ℝ) := ‖profile ((c*σ)*s)‖^2
  let V (m n : ℕ) := (m:ℝ)^2 * yieldAt c (σ/m) n
  have hf : Continuous f := (continuous_profile.comp (continuous_const.mul continuous_id)).norm.pow 2
  have hpos : 0 < f 0 := by
    simp only [f, mul_zero, profile_zero, norm_div, norm_one, norm_two_c]
    norm_num
  have htail (m : ℕ) (hm : 0 < m) (n : ℕ) :
      |V m n| ≤ (Phase.firstBound 1 ^ 2 / c ^ 2) * (m:ℝ)^2 / ((n:ℝ)+1)^2 := by
    unfold V
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (yield_nonneg _ _ _))]
    refine (mul_le_mul_of_nonneg_left (yield_le hc (scaled_time hs hm).2 n)
      (sq_nonneg (m:ℝ))).trans_eq ?_
    ring
  obtain ⟨J,hJ,hi,hu⟩ := VolumeUVRiemann.limit (V := V) hf hpos
    (fun _ _ => sq_nonneg _) (yield_local c hs) ⟨_,htail⟩
  refine ⟨J,hJ,hi,hu.congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  dsimp only [V]
  rw [tsum_mul_left]
  field_simp

theorem yield_limit {c σ J : ℝ} (hc : c ≠ 0) (hs : |σ| = 1)
    (hj : Tendsto (fun L : ℕ => ∫ s in (0:ℝ)..(L:ℝ), ‖profile ((c*σ)*s)‖^2)
      atTop (𝓝 J)) :
    Tendsto (fun m : ℕ => (m:ℝ) * ∑' n, yieldAt c (σ/m) n) atTop (𝓝 J) := by
  obtain ⟨_,_,hi,hu⟩ := yield_exists hc hs
  rwa [← tendsto_nhds_unique hi hj]

#print axioms yieldAt
#print axioms yield_nonneg
#print axioms yield_le
#print axioms yield_summable
#print axioms yield_local
#print axioms yield_exists
#print axioms yield_limit

end ADM.Gowdy.VolumeUV
