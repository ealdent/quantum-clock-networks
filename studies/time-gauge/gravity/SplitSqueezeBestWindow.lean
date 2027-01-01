import SplitSqueezeWindow

/-! # Optimize the clock window over all positive uniform widths -/
noncomputable section
namespace ADM.Split.Squeeze.Band
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM Repeat FlatPair
variable {n : ℕ}
attribute [local irreducible] SplitADM.kinetic SplitADM.potential Moment.cell Moment.A
open Cost
variable {j : ℕ}
open scoped InnerProductSpace ComplexConjugate
open LocalPulse

variable {α : Type*} {l : Filter α} {J : α → ℕ} {T η : α → ℝ}

theorem best_frequency (n : ℕ) {p : ℝ} (hp : 0 < p) :
    frequency n (bestWidth n p) (bestRatio n p) ≤ 2 * speed n p := by
  rw [frequency,best_product n hp]
  exact best_bound n hp

/-- A whole return window is attainable precisely below the optimal scale,
even when Planck's parameter changes with the cutoff. -/
theorem optimal_window (hJ : Tendsto J l atTop)
    (hη : ∀ᶠ i in l, 0 < η i) (hT : ∀ᶠ i in l, 0 ≤ T i) (e : α → ℝ) :
    (∃ d r : α → ℝ, (∀ᶠ i in l, 0 < d i ∧ 0 < r i ∧ d i^2 * r i = η i) ∧
        Returns l J d r e T) ↔
      Tendsto (fun i => T i * speed (W.index (J i)) (η i)) l (𝓝 0) := by
  constructor
  · rintro ⟨d,r,h,hret⟩
    have hlim := (returns_iff hJ (h.mono fun _ a => a.1)
      (h.mono fun _ a => a.2.1) hT).mp hret
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [hT,hη] with i ht hp
      exact mul_nonneg ht (speed_pos _ hp).le
    filter_upwards [hT,h] with i ht h
    apply mul_le_mul_of_nonneg_left _ ht
    rw [frequency,h.2.2]
    exact speed_le _ h.1 h.2.1 h.2.2
  · intro h
    let s := fun i => W.index (J i)
    refine ⟨fun i => bestWidth (s i) (η i), fun i => bestRatio (s i) (η i),
      hη.mono fun i hp => ⟨bestWidth_pos _ hp,bestRatio_pos _ hp,best_product _ hp⟩,?_⟩
    apply (returns_iff hJ (hη.mono fun i hp => bestWidth_pos (s i) hp)
      (hη.mono fun i hp => bestRatio_pos (s i) hp) hT).mpr
    have h₂ := h.const_mul 2
    rw [mul_zero] at h₂
    refine squeeze_zero' ?_ ?_ h₂
    · filter_upwards [hT,hη] with i ht hp
      exact mul_nonneg ht (frequency_pos _ (bestWidth_pos _ hp).ne' (bestRatio_pos _ hp)).le
    filter_upwards [hT,hη] with i ht hp
    rw [mul_left_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left (best_frequency _ hp) ht

#print axioms best_frequency
#print axioms optimal_window

end ADM.Split.Squeeze.Band
