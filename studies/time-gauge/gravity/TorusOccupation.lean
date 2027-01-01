import TorusOccupationControl

/-! # Zero-label localization from subcritical occupation numbers -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Occupation
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000
open Packet (Labels Localized)

variable {ψ : ℝ → ↥neutral} {N : AllMode → ℝ → ℝ} {M : ℝ → ℝ} {K : ℝ → ℕ}

/-- Each fixed mode only needs a finite bound for sufficiently small positive h.
The threshold can depend on the mode, with no uniformity or total-number bound. -/
theorem localized_of_eventually_mode_bound (hu : ∀ h > 0, ‖ψ h‖ = 1)
    (hm : ∀ i, ∀ᶠ h in 𝓝[>] 0, ModeBound (ψ h).val i (N i h))
    (hl : ∀ i, Tendsto (fun h => h * N i h) (𝓝[>] 0) (𝓝 0)) :
    Localized (0 : Labels) ψ := by
  refine ⟨hu,?_⟩
  intro U hU η hη
  obtain ⟨s,r,hr,hbox⟩ := box_inside hU
  have hid : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have ht (i : AllMode) : Tendsto (fun h => (h + h * N i h) / (r i)^2)
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_add,zero_div] using (hid.add (hl i)).div_const ((r i)^2)
  have hsum := tendsto_finset_sum s (fun i _ => ht i)
  rw [Finset.sum_const_zero] at hsum
  have hb : ∀ᶠ h in 𝓝[>] 0, ∀ i ∈ s, ModeBound (ψ h).val i (N i h) :=
    (eventually_all_finset s).mpr (fun i _ => hm i)
  filter_upwards [self_mem_nhdsWithin,hb,hsum.eventually (gt_mem_nhds hη)] with h hh hN he
  exact (controls (hu h hh) hh (fun i _ => hr i) hbox hN).mono Subset.rfl (le_of_lt he)

/-- An upper bound on each mode mean, with h times that bound vanishing. -/
theorem localized_of_mode_bound (hu : ∀ h > 0, ‖ψ h‖ = 1)
    (hm : ∀ h > 0, ∀ i, ModeBound (ψ h).val i (N i h))
    (hl : ∀ i, Tendsto (fun h => h * N i h) (𝓝[>] 0) (𝓝 0)) :
    Localized (0 : Labels) ψ := by
  refine localized_of_eventually_mode_bound hu (fun i => ?_) hl
  filter_upwards [self_mem_nhdsWithin] with h hh using hm h hh i

theorem localized_of_mode_mean (hu : ∀ h > 0, ‖ψ h‖ = 1)
    (hm : ∀ h > 0, ∀ i, HasSum (fun μ : AllOcc =>
      (μ.count i : ℝ) * ‖(ψ h).val μ‖^2) (N i h))
    (hl : ∀ i, Tendsto (fun h => h * N i h) (𝓝[>] 0) (𝓝 0)) :
    Localized (0 : Labels) ψ :=
  localized_of_mode_bound hu (fun h hh i => ModeBound.of_hasSum (hm h hh i)) hl

theorem localized_of_total_bound (hu : ∀ h > 0, ‖ψ h‖ = 1)
    (hm : ∀ h > 0, TotalBound (ψ h).val (M h))
    (hl : Tendsto (fun h => h * M h) (𝓝[>] 0) (𝓝 0)) :
    Localized (0 : Labels) ψ :=
  localized_of_mode_bound (N:=fun _ => M) hu (fun h hh => (hm h hh).mode) (fun _ => hl)

/-- The full expected particle number can grow as long as h times it vanishes. -/
theorem localized_of_total_mean (hu : ∀ h > 0, ‖ψ h‖ = 1)
    (hm : ∀ h > 0, HasSum (fun μ : AllOcc => (μ.card : ℝ) * ‖(ψ h).val μ‖^2) (M h))
    (hl : Tendsto (fun h => h * M h) (𝓝[>] 0) (𝓝 0)) :
    Localized (0 : Labels) ψ :=
  localized_of_total_bound hu (fun h hh => TotalBound.of_hasSum (hm h hh)) hl

/-- A moving hard cap on particle number suffices with no spatial cutoff. -/
theorem localized_of_particle_cap (hu : ∀ h > 0, ‖ψ h‖ = 1)
    (hc : ∀ h > 0, ParticleCap (ψ h).val (K h))
    (hl : Tendsto (fun h => h * (K h : ℝ)) (𝓝[>] 0) (𝓝 0)) :
    Localized (0 : Labels) ψ :=
  localized_of_total_bound (M:=fun h => K h) hu
    (fun h hh => (hc h hh).total (by rw [Submodule.norm_coe,hu h hh])) hl

#print axioms localized_of_eventually_mode_bound
#print axioms localized_of_mode_bound
#print axioms localized_of_mode_mean
#print axioms localized_of_total_bound
#print axioms localized_of_total_mean
#print axioms localized_of_particle_cap

end ADM.Quantum.AntiWick.Infinite.Occupation
