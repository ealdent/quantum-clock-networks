import TorusMotionKineticWeight

/-! # Moving kinetic term on the infinite atlas

Only the free initial data are held fixed in this estimate. The true
corrected momentum and the homogeneous geometry can both change. -/
noncomputable section
namespace ADM.Quantum.Motion
open TorusSpace Wheeler Filter
open scoped Topology
open TorusAtlas (Atlas Ball)
open TorusStaticKin (reduce hess)
open TorusLapse (Cap)
open Real (sqrt)
open LatticeLift (kin)
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1400000

variable {s c C K δ η m y : ℝ} {u : Atlas s c} {d e : Input}

namespace Kinetic

theorem steps (hk : 1 ≤ K)
    (hb : ∀ᶠ d in 𝓝 (center s), Base u d K)
    (hd : ∀ᶠ p in 𝓝 (center s,center s), waveQ p.1 = waveQ p.2 → freeP p.1 = freeP p.2 →
      M (waveP u p.1 - waveP u p.2) ≤ K * ‖p.1 - p.2‖ * waveSize p.2) :
    ∃ C : ℝ, 36*K ≤ C ∧ ∀ᶠ p in 𝓝 (center s,center s),
      waveQ p.1 = waveQ p.2 → freeP p.1 = freeP p.2 → Step u p.1 p.2 K C := by
  obtain ⟨A,hA,hq⟩ := q_lip u
  obtain ⟨B,hB,hw⟩ := w_lip u
  obtain ⟨D,hD,hv⟩ := divergence_diff u
  let C := 36*K + A + B + D
  have hk' : 36*K ≤ C := by unfold C; linarith only [hA,hB,hD]
  have hc : K ≤ C := by linarith only [hk,hk']
  have hA' : A ≤ C := by unfold C; linarith only [hk,hB,hD]
  have hB' : B ≤ C := by unfold C; linarith only [hk,hA,hD]
  have hD' : D ≤ C := by unfold C; linarith only [hk,hA,hB]
  have h₁ := continuous_fst.tendsto (center s,center s)
  have h₂ := continuous_snd.tendsto (center s,center s)
  have hl : Tendsto (fun p : Input × Input => (low p.1,low p.2))
      (𝓝 (center s,center s)) (𝓝 (center s,center s)) :=
    ((low_tendsto s).comp h₁).prodMk_nhds ((low_tendsto s).comp h₂)
  refine ⟨C,hk',?_⟩
  filter_upwards [h₁.eventually hb,h₂.eventually hb,hl.eventually hq,
    hl.eventually hw,hv,hd] with p h₁ h₂ hq hw hv hd hx hp
  have hc₀ : 0 ≤ C := by linarith only [hk,hc]
  have hd₀ := norm_nonneg (p.1 - p.2)
  refine ⟨h₂,h₁,?_,?_,?_,?_⟩
  · intro x
    exact (hq x).le (mul_le_mul hA' (low_lipschitz _ _) (norm_nonneg _) hc₀)
  · have hw₀ := hw 0
    rw [map_sub] at hw₀
    exact hw₀.trans (mul_le_mul hB' (low_lipschitz _ _) (norm_nonneg _) hc₀)
  · exact (hd hx hp).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc hd₀) (size_pos p.2))
  · exact (hv hx).trans (mul_le_mul (mul_le_mul_of_nonneg_right hD' hd₀)
      (grad_size _) (G_nonneg _) (mul_nonneg hc₀ hd₀))

end Kinetic

/-- One constant controls both the term itself and the secant in
homogeneous position, momentum and clock coordinates. -/
theorem kinetic {K : ℝ} (hk : 1 ≤ K)
    (ha : ∀ᶠ d in 𝓝 (center s), Absorbed u d K)
    (hb : ∀ᶠ d in 𝓝 (center s), M (waveP u d) ≤ K * waveSize d)
    (hd : ∀ᶠ p in 𝓝 (center s,center s), waveQ p.1 = waveQ p.2 → freeP p.1 = freeP p.2 →
      M (waveP u p.1 - waveP u p.2) ≤ K * ‖p.1 - p.2‖ * waveSize p.2) :
    ∃ C : ℝ, 0 < C ∧
      (∀ᶠ d in 𝓝 (center s), |kineticTerm u d| ≤ C * sqrt (excess u d) * waveSize d) ∧
      (∀ᶠ p in 𝓝 (center s,center s), waveQ p.1 = waveQ p.2 → freeP p.1 = freeP p.2 →
        |kineticTerm u p.1 - kineticTerm u p.2| ≤ C * ‖p.1 - p.2‖ * waveSize p.2 *
          (sqrt (excess u p.2) + ‖p.1 - p.2‖ * waveSize p.2)) := by
  have h₀ := Kinetic.base_near ha hb
  obtain ⟨C,hc,h₁⟩ := Kinetic.steps hk h₀ hd
  refine ⟨Kinetic.price C,Kinetic.price_pos (by linarith only [hk,hc]),?_,?_⟩
  · exact h₀.mono fun _ h => h.kinetic hk hc
  · exact h₁.mono fun _ h hx hp => (h hx hp).kinetic hk hc

#print axioms Kinetic.steps
#print axioms kinetic
end ADM.Quantum.Motion
