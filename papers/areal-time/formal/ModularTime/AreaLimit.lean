import ModularTime.AreaTransport
import ModularTime.AreaMismatch

/-! A near-vacuum subsequence at two slices fixes the same inverse eighth
power of area. No phase non-resonance hypothesis enters. -/
noncomputable section
namespace ModularTime.Gowdy
open Real Set Filter Moments
open scoped Topology

theorem Track.polar (a b c x y z : ℝ) :
    (Track.normSq (a+x) (b+y) (c+z) - Track.normSq a b c -
      Track.normSq x y z)^2 ≤ 4*Track.normSq a b c * Track.normSq x y z := by
  unfold Track.normSq
  linarith only [sq_nonneg (a*y-b*x),sq_nonneg (a*z-c*x),sq_nonneg (b*z-c*y)]

namespace Moments
variable {h : ℝ} (m : Moments h)

theorem track_polar (z : ℝ) :
    (m.track z / h^8 - m.distAd z / h^8 - (1 + scaled h z))^2 ≤
      4*(m.distAd z / h^8)*scaled h z := by
  have hp := m.hp
  have a := Track.polar (m.P z-adP h z) (m.Q z-adQ h z) (m.R z-adR h z)
    (adP h z-Track.P h z) (adQ h z-Track.Q h z) (adR h z-Track.R h z)
  simp only [sub_add_sub_cancel] at a
  change (Track.normSq (m.dP z) (m.dQ z) (m.dR z) - m.distAd z - mismatch h z)^2 ≤
    4*m.distAd z*mismatch h z at a
  rw [mismatch_eq] at a
  have e : m.track z = Track.normSq (m.dP z) (m.dQ z) (m.dR z) + h^8 := rfl
  rw [e]
  field_simp
  linarith only [a]

end Moments

namespace Waves
variable {w : Waves} {s t z : ℝ} {j : ℕ → ℕ}

/-- A common subsequence with scaled excess tending to zero. The critical
harmonic sum need not give this on the whole sequence. -/
theorem quiet_subseq {e : ℕ → ℝ} (he : ∀ n, 0 ≤ e n) (hc : budget 7 e) :
    ∃ j : ℕ → ℕ, Tendsto j atTop atTop ∧
      Tendsto (fun n => e (j n)/(tick (j n))^8) atTop (𝓝 0) := by
  have hs := (budget.nat (a:=7)).mp hc
  have h (n : ℕ) : ∃ i ≥ n, e i/(tick i)^8 ≤ tick n := by
    by_contra! hn
    have hp := tick_pos n
    have bad : Summable (fun i => tick n * tick i) := by
      apply Summable.of_norm_bounded_eventually_nat hs
      filter_upwards [eventually_ge_atTop n] with i hi
      have hu := tick_pos i
      rw [Real.norm_eq_abs,abs_of_pos (by positivity)]
      have a := mul_le_mul_of_nonneg_right (hn i hi).le hu.le
      exact a.trans_eq (by field_simp)
    exact no_tick ((bad.mul_left (tick n)⁻¹).congr (fun i => by field_simp))
  choose j hj hb using h
  exact ⟨j,tendsto_atTop_mono hj tendsto_id,
    squeeze_zero (fun n => div_nonneg (he _) (pow_pos (tick_pos _) _).le) hb small_tick⟩

theorem track_limit (hz : 0 < z) (hj : Tendsto j atTop atTop)
    (he : Tendsto (fun n => (w (j n)).adExcess z/(tick (j n))^8) atTop (𝓝 0)) :
    Tendsto (fun n => (w (j n)).track z/(tick (j n))^8) atTop
      (𝓝 (1+9/(128*z^8))) := by
  have ht : Tendsto (fun n => tick (j n)) atTop (𝓝 0) := small_tick.comp hj
  have hae : ∀ᶠ n in atTop, (w (j n)).adExcess z ≤ 1 := by
    have hu := he.mul (ht.pow 8)
    have he0 : Tendsto (fun n => (w (j n)).adExcess z) atTop (𝓝 0) := by
      simp only [zero_mul] at hu
      exact hu.congr' (Eventually.of_forall fun n => div_mul_cancel₀ _ (pow_ne_zero _
        (tick_pos _).ne'))
    exact (he0.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h => h.le
  let D (n : ℕ) := (w (j n)).distAd z/(tick (j n))^8
  have hd : Tendsto D atTop (𝓝 0) := by
    have ha := he.const_mul 408
    rw [mul_zero] at ha
    refine squeeze_zero' (Eventually.of_forall ?_) ?_ ha
    · intro n; unfold D distAd Track.normSq; positivity
    · filter_upwards [hae,ht.eventually (gt_mem_nhds hz)] with n hn hnz
      unfold D
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right ((w (j n)).ad_near hz hnz.le hn).2 (by positivity)
  have hm : Tendsto (fun n => scaled (tick (j n)) z) atTop (𝓝 (9/(128*z^8))) :=
    (scaled_limit z).comp hj
  let error (n : ℕ) := (w (j n)).track z/(tick (j n))^8 - D n - (1+scaled (tick (j n)) z)
  have herror : Tendsto error atTop (𝓝 0) := by
    have hu := (hd.const_mul 4).mul hm
    rw [mul_zero,zero_mul] at hu
    have hv : Tendsto (fun n => (error n)^2) atTop (𝓝 0) :=
      squeeze_zero (fun _ => sq_nonneg _) (fun n => (w (j n)).track_polar z) hu
    rw [tendsto_zero_iff_abs_tendsto_zero]
    simpa only [Real.sqrt_sq_eq_abs,Real.sqrt_zero,Function.comp_def] using hv.sqrt
  have result := (herror.add hd).add (hm.const_add 1)
  simp only [zero_add] at result
  exact result.congr' (Eventually.of_forall fun n => by unfold error; ring)

theorem quiet_unique (hs : 0 < s) (ht : 0 < t) (hj : Tendsto j atTop atTop)
    (ha : Tendsto (fun n => (w (j n)).adExcess s/(tick (j n))^8) atTop (𝓝 0))
    (hb : Tendsto (fun n => (w (j n)).adExcess t/(tick (j n))^8) atTop (𝓝 0)) :
    s = t := by
  have h1 := track_limit hs hj ha
  have h2 := track_limit ht hj hb
  have hu : Tendsto (fun n => tick (j n)) atTop (𝓝 0) := small_tick.comp hj
  have hv := (hu.const_mul (2*change s t)).mul h1
  rw [mul_zero,zero_mul] at hv
  have hl : Tendsto (fun n => (w (j n)).track t/(tick (j n))^8 -
      (w (j n)).track s/(tick (j n))^8) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hv
    have hc := hu.const_mul (change s t)
    rw [mul_zero] at hc
    filter_upwards [hc.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with n hn
    have hp := tick_pos (j n)
    simp only [Function.comp_apply, ← sub_div, abs_div,abs_of_pos (pow_pos hp 8),← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((w (j n)).move hs ht (tick_unit _) hn.le) (by positivity)
  have h := tendsto_nhds_unique (h2.sub h1) hl
  have he : 9/(128*t^8) = 9/(128*s^8) := by linarith
  field_simp at he
  exact (pow_left_inj₀ hs.le ht.le (by decide : (8:ℕ) ≠ 0)).mp (by linarith)

end Waves
end ModularTime.Gowdy
