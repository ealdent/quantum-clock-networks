import GowdySpectrumEstimator

/-!
# Stability under an additive o(1/k) error on the lines

A harmonic Cesàro estimate handles errors that need not be summable.
No rate of convergence of the measurement error is imposed.
-/
noncomputable section
namespace ADM.Gowdy.Operator.Spectrum
open MeasureTheory Weyl Physical Renorm Product Filter UV
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2048


namespace Calibration
open Asymptotics

theorem harmonic_mono : Monotone harmonicSum :=
  fun _ _ h => Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
    (fun i _ _ => one_div_nonneg.mpr (freq_pos i).le)

theorem harmonic_control {g : ℕ → ℕ} (hg : ∀ n, g n ≤ 4*n) :
    (harmonicSum ∘ g) =O[atTop] triple harmonicSum := by
  refine isBigO_iff.mpr ⟨2,?_⟩
  filter_upwards [triple_diverges.eventually (eventually_ge_atTop 4)] with n hn
  have h₁ := harmonic_mono (show g n ≤ 2*(2*n) by have := hg n; omega)
  have h₂ := harmonic_mono (show 2*n ≤ 3*n by omega)
  have h₃ : 0 ≤ harmonicSum (g n) :=
    Finset.sum_nonneg (fun i _ => one_div_nonneg.mpr (freq_pos i).le)
  rw [Function.comp_apply,Real.norm_of_nonneg h₃,Real.norm_of_nonneg (by linarith : 0 ≤ triple harmonicSum n)]
  unfold triple at *
  linarith [harmonic_step n,harmonic_step (2*n)]

theorem stable_sums {e : ℕ → ℝ} (h : Tendsto (fun i => freq i * e i) atTop (𝓝 0)) :
    Tendsto (subleading e) atTop (𝓝 0) := by
  have hl : e =o[atTop] (fun i => 1/freq i) := by
    refine isLittleO_of_tendsto (fun i hi => ?_) (h.congr' (Eventually.of_forall fun i => ?_))
    · exact False.elim ((one_div_pos.mpr (freq_pos i)).ne' hi)
    · dsimp only
      rw [div_div_eq_mul_div,div_one,mul_comm]
  have hs : partialSum e =o[atTop] harmonicSum :=
    hl.sum_range (fun i => one_div_nonneg.mpr (freq_pos i).le) harmonic_diverges
  have hr (g : ℕ → ℕ) (h₁ : ∀ i, i ≤ g i) (h₂ : ∀ i, g i ≤ 4*i) :
      (partialSum e ∘ g) =o[atTop] triple harmonicSum :=
    (hs.comp_tendsto (tendsto_atTop_mono h₁ tendsto_id)).trans_isBigO (harmonic_control h₂)
  have h₁ := hr id (fun i => le_rfl) (by intro i; dsimp; omega)
  have h₂ := hr (fun i => 2*i) (by intro i; dsimp; omega) (by intro i; dsimp; omega)
  have h₃ := hr (fun i => 3*i) (by intro i; dsimp; omega) (by intro i; dsimp; omega)
  exact ((((h₁.const_mul_left 3).sub (h₂.const_mul_left 3)).add h₃).const_mul_left 16).tendsto_div_nhds_zero

variable {a t : ℝ} {f g : ℕ → ℝ}

theorem stable_limit (h : Fits f a t) (ha : 0 < a) (ht : 0 < t) (hne : t ≠ a)
    (hnoise : Tendsto (fun i => freq i * (g i-f i)) atTop (𝓝 0)) :
    Tendsto (estimate g) atTop (𝓝 (a,t)) := by
  let e := fun i => g i - f i
  have hd : Tendsto (leading g) atTop (𝓝 (t-a)) := by
    have h₁ := hnoise.div_atTop freq_tendsto
    have h₂ : Tendsto e atTop (𝓝 0) := h₁.congr' (Eventually.of_forall fun i =>
      mul_div_cancel_left₀ _ (freq_pos i).ne')
    have hl := h.elapsed.add ((h₂.const_mul 2).div_atTop freq_tendsto)
    rw [add_zero] at hl
    exact hl.congr' (Eventually.of_forall fun i => by dsimp only [e,leading]; ring)
  have hi : Tendsto (subleading g) atTop (𝓝 (1/a - 1/t)) := by
    have hl := h.subleading_limit.add (stable_sums (e := e) hnoise)
    rw [add_zero] at hl
    refine hl.congr' (Eventually.of_forall fun i => ?_)
    simp only [subleading,partialSum,triple,e,Finset.sum_sub_distrib]
    ring
  have hq : 1/a-1/t ≠ 0 := by
    rw [one_div,one_div,sub_ne_zero,Ne,inv_inj]
    exact Ne.symm hne
  have hs := ((hd.pow 2).add ((hd.const_mul 4).div hi hq)).sqrt
  rw [endpoint_sum ha ht hne] at hs
  have he := ((hs.sub hd).div_const 2).prodMk_nhds ((hs.add hd).div_const 2)
  rw [show (t+a-(t-a))/2 = a by ring,show (t+a+(t-a))/2 = t by ring] at he
  exact he

#print axioms stable_sums
#print axioms stable_limit
end Calibration
end ADM.Gowdy.Operator.Spectrum
