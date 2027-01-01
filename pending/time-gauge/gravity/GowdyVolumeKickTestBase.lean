import GowdyVolumeKickLimit

/-! # Two-sided quadratic displacement from the launch derivative

Cauchy's mean value theorem compares the change of the action with t².
Only the derivative of the speed at launch is needed. -/

noncomputable section
namespace ADM.Gowdy.VolumeKickTest
open Filter Set MeasureTheory
open VolumeAdditive (action limit)
open VolumeSize (original shifted)
open VolumeRotor (lattice regulator)
open VolumeTrial (state state_norm)
open scoped Topology InnerProductSpace ENNReal
set_option maxHeartbeats 1100000
set_option maxRecDepth 3300
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 3400

private theorem between {f g : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (g t) t)
    (hf₀ : f 0 = 0) (hg₀ : g 0 = 0) {t : ℝ} (ht : t ≠ 0) :
    ∃ x : ℝ, x ≠ 0 ∧ |x| < |t| ∧ f t / t^2 = slope g 0 x / 2 := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have hd (x : ℝ) : HasDerivAt (fun u : ℝ => u^2) (2*x) x := by
    simpa only [sq, one_mul, mul_one, ← two_mul] using (hasDerivAt_id' x).mul (hasDerivAt_id' x)
  have hm {a b : ℝ} (hab : a < b) :=
    exists_ratio_hasDerivAt_eq_ratio_slope f g hab hc.continuousOn (fun x _ => hf x)
      (fun u => u^2) (fun u => 2*u) (continuous_id.pow 2).continuousOn (fun x _ => hd x)
  have hp : ∃ x : ℝ, x ≠ 0 ∧ |x| < |t| ∧ t^2 * g x = f t * (2*x) := by
    rcases ht.lt_or_gt with h | h
    · obtain ⟨x, hx, he⟩ := hm h
      refine ⟨x, hx.2.ne, ?_, ?_⟩
      · rw [abs_of_neg hx.2, abs_of_neg h]
        exact neg_lt_neg hx.1
      simpa only [hf₀, zero_pow (by decide : (2:ℕ) ≠ 0), zero_sub, neg_mul,
        neg_inj] using he
    obtain ⟨x, hx, he⟩ := hm h
    refine ⟨x, hx.1.ne', ?_, ?_⟩
    · rw [abs_of_pos hx.1, abs_of_pos h]
      exact hx.2
    simpa only [hf₀, zero_pow (by decide : (2:ℕ) ≠ 0), sub_zero] using he
  obtain ⟨x, hx, hl, he⟩ := hp
  refine ⟨x, hx, hl, ?_⟩
  rw [slope_def_field, hg₀, sub_zero, sub_zero]
  field_simp
  linarith only [he]

theorem quadratic {f g : ℝ → ℝ} {c : ℝ} (hf : ∀ t, HasDerivAt f (g t) t)
    (hf₀ : f 0 = 0) (hg₀ : g 0 = 0) (hd : HasDerivAt g c 0) :
    Tendsto (fun t : ℝ => f t / t^2) (𝓝[≠] 0) (𝓝 (c/2)) := by
  have hs := (hasDerivAt_iff_tendsto_slope.mp hd).div_const 2
  apply Metric.tendsto_nhdsWithin_nhds.mpr
  intro ε hε
  obtain ⟨r, hr, hs'⟩ := Metric.tendsto_nhdsWithin_nhds.mp hs ε hε
  refine ⟨r, hr, ?_⟩
  intro t ht htr
  obtain ⟨x, hx, hxt, he⟩ := between hf hf₀ hg₀ (show t ≠ 0 from ht)
  rw [he]
  apply hs' hx
  rw [Real.dist_eq, sub_zero] at htr ⊢
  exact hxt.trans htr

#print axioms quadratic

end ADM.Gowdy.VolumeKickTest
