import ModularTime.AreaDateSigns

/-! On the part of the angle interval admitting both signs, reflect at pi/2.
The weighted third moment then dominates the product of the first two. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Date
open Real Finset
set_option maxHeartbeats 1350000

open MeasureTheory intervalIntegral
variable {k m b : ℝ}

theorem reflect_nonnegative {f : ℝ → ℝ} (hf : Continuous f)
    (hb : π/2 ≤ b) (hg : ∀ t ∈ Set.Icc (π-b) b, 0 ≤ f t + f (π-t)) :
    0 ≤ ∫ x in π-b..b, f x := by
  have ht : 0 ≤ ∫ x in π-b..b, f x+f (π-x) :=
    integral_nonneg (by linarith) hg
  have hc : Continuous (fun x => f (π-x)) := hf.comp (continuous_const.sub continuous_id')
  rw [integral_add (hf.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
    integral_comp_sub_left,sub_sub_cancel] at ht
  linarith only [ht]

theorem folded_nonnegative (hk : 0 < k) (hm : 0 ≤ m)
    (hb : b ∈ Set.Icc (0:ℝ) π) (hkb : 0 ≤ 1+k*cos b) :
    ∃ p, 0 ≤ ∫ t in (0:ℝ)..b, residual k m p (cos t) := by
  rcases le_total b (π/2) with h|h
  · refine ⟨m^2,integral_nonneg hb.1 ?_⟩
    intro t ht
    exact unpaired hk.le hm (cos_nonneg_of_mem_Icc
      ⟨by linarith [ht.1,pi_pos],ht.2.trans h⟩)
  have ha := sub_nonneg.mpr hb.2
  have hc : π-b ≤ b := by linarith
  have hd : π-b ∈ Set.Icc (0:ℝ) π := ⟨ha,hc.trans hb.2⟩
  have hu : 0 ≤ -cos b := by
    have hp := antitoneOn_cos (show π/2 ∈ Set.Icc (0:ℝ) π by
      constructor <;> linarith [pi_pos]) hb h
    rw [cos_pi_div_two] at hp
    exact neg_nonneg.mpr hp
  obtain ⟨p,hp,hq⟩ := separating hk hm hu (by linarith only [hkb])
  let f := fun t => residual k m p (cos t)
  have hf : Continuous f := by unfold f residual; fun_prop
  refine ⟨p,?_⟩
  change 0 ≤ ∫ t in (0:ℝ)..b, f t
  rw [← integral_add_adjacent_intervals (b:=π-b) (hf.intervalIntegrable _ _)
    (hf.intervalIntegrable _ _)]
  apply add_nonneg
  · apply integral_nonneg ha
    intro t ht
    apply hp
    rw [← cos_pi_sub b]
    exact antitoneOn_cos ⟨ht.1,ht.2.trans hd.2⟩ hd ht.2
  apply reflect_nonnegative hf h
  intro t ht
  have ht' : t ∈ Set.Icc (0:ℝ) π := ⟨ha.trans ht.1,ht.2.trans hb.2⟩
  dsimp [f]
  rw [cos_pi_sub]
  apply hq
  rw [abs_le,neg_neg,← cos_pi_sub b]
  exact ⟨antitoneOn_cos ht' hb ht.2,antitoneOn_cos hd ht' ht.1⟩

def centered (k m t : ℝ) := (cos t-m)*(1+k*cos t)

theorem covariance (hk : 0 < k) (hm : 0 ≤ m)
    (hb : b ∈ Set.Icc (0:ℝ) π) (hkb : 0 ≤ 1+k*cos b)
    (hi : (∫ t in (0:ℝ)..b, centered k m t) = 0) :
    (∫ t in (0:ℝ)..b, (sin t)^2*centered k m t) ≤ 0 := by
  obtain ⟨p,hp⟩ := folded_nonnegative hk hm hb hkb
  have he : (fun t => residual k m p (cos t)) =
      fun t => (1-p)*centered k m t - (sin t)^2*centered k m t := by
    funext t
    unfold residual centered
    linear_combination (cos t-m)*(1+k*cos t)*sin_sq_add_cos_sq t
  have hc : Continuous (centered k m) := by unfold centered; fun_prop
  rw [he,integral_sub ((continuous_const.mul hc).intervalIntegrable _ _)
    (((continuous_sin.pow 2).mul hc).intervalIntegrable _ _),intervalIntegral.integral_const_mul,hi] at hp
  linarith only [hp]

end ModularTime.Gowdy.HistoryReader.Date
