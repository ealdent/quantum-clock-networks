import ModularTime.AreaFollowMetric
import ModularTime.AreaFollowBand

/-! Limiting action bound at the latest mark t. We may discard any
initial segment ending at j*t → 0 and any tail starting at j*t → ∞.
This allows the charge per excited pair on the retained band to diverge. -/
noncomputable section
namespace ModularTime.Gowdy.Follow
open Real Filter Topology
set_option maxHeartbeats 1700000

def kept (J N : ℕ) := Finset.range N \ Finset.range J
def weight (t : ℝ) (j : ℕ) := tilt ((j+1:ℝ)*t)
def measureBand (J N : ℕ) (t : ℝ) := ∑ j ∈ kept J N, weight t j^2
def factor (b : ℝ) := √(1+b)-√b

variable {J N : ℕ → ℕ} {t c b d : ℕ → ℝ} {B : ℝ}

theorem band_mesh (hp : ∀ n, 0 < t n) (ht : Tendsto t atTop (𝓝 0))
    (hl : Tendsto (fun n => (J n:ℝ)*t n) atTop (𝓝 0))
    (hu : Tendsto (fun n => (N n:ℝ)*t n) atTop atTop) (hj : ∀ n, J n ≤ N n) :
    Tendsto (fun n => t n*measureBand (J n) (N n) (t n)) atTop (𝓝 (π/32)) := by
  have he := Early.mesh_finite metric_envelope hp ht hl
  rw [Set.Ioc_self,MeasureTheory.setIntegral_empty] at he
  have hs := (metric_limit hp ht hu).sub he
  rw [sub_zero] at hs
  refine hs.congr' ?_
  filter_upwards with n
  unfold Early.sample measureBand kept
  rw [← mul_sub,← Finset.sum_sdiff_eq_sub (Finset.range_mono (hj n))]
  rfl

theorem factor_inverse (hb : 0 ≤ B) :
    factor B*(√B+√(1+B)) = 1 := by
  unfold factor
  linarith only [Real.sq_sqrt hb,Real.sq_sqrt (show 0 ≤ 1+B by positivity)]

theorem factor_pos (hb : 0 ≤ B) : 0 < factor B :=
  sub_pos.mpr (Real.sqrt_lt_sqrt hb (by linarith))

theorem threshold {a r : ℝ} (ha : 0 < a) (hb : 0 ≤ B)
    (hr : 0 ≤ r) (h : r < a*factor B^2) :
    √r*(√B+√(1+B)) < √a := by
  have hm := Real.sqrt_lt_sqrt hr h
  rw [Real.sqrt_mul ha.le,Real.sqrt_sq (factor_pos hb).le] at hm
  have hh := mul_lt_mul_of_pos_right hm (show 0 < √B+√(1+B) by positivity)
  rwa [mul_assoc (√a),factor_inverse hb,mul_one] at hh

theorem eventual_floor {T : ℕ → ℝ} {a : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    (hp : ∀ n, 0 < t n) (hd : ∀ n, 0 ≤ d n)
    (ht : Tendsto (fun n => t n*T n) atTop (𝓝 a))
    (he : Tendsto b atTop (𝓝 B)) (hk : Tendsto (fun n => √(t n)*c n) atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, √(T n) ≤ √(d n)*(√(b n)+√(1+b n))+c n*√(b n)) :
    ∀ r < a*factor B^2, ∀ᶠ n in atTop, r < t n*d n := by
  intro r hr
  rcases lt_or_ge r 0 with hn|hn
  · exact Eventually.of_forall fun n => hn.trans_le (mul_nonneg (hp n).le (hd n))
  have h1 := ((he.sqrt.add ((he.const_add 1).sqrt)).const_mul (√r)).add (hk.mul he.sqrt)
  rw [zero_mul,add_zero] at h1
  filter_upwards [h1.eventually_lt ht.sqrt (threshold ha hB hn hr),h] with n hh hs
  by_contra! he'
  have hd' := Real.sqrt_le_sqrt he'
  rw [Real.sqrt_mul (hp n).le] at hd' hh
  have h2 := mul_le_mul_of_nonneg_right hd'
    (show 0 ≤ √(b n)+√(1+b n) by positivity)
  have h3 := mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg (t n))
  linarith only [h2,h3,hh]

end ModularTime.Gowdy.Follow
