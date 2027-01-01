import TorusShellScreen

/-! # One projected family prepared before choosing a growing test section -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Shell
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open LatticeCharge (Site)
open TorusQuantum (Mode Occ)
open TorusSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

variable {S : Finset Site}


open TorusAtlas.Clip
open LatticeCharge (idx)
open LatticeAtlas (envelope envelope_pos)
variable (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)


open Packet (Tile tolerance tolerance_pos tolerance_zero)

structure Calibrated (α : Labels) (t : ℝ → Tile) (ε : ℝ → ℝ) : Prop where
  active : Tendsto (fun h => (t h).sectionSet) (𝓝[>] 0) atTop
  small : Tendsto ε (𝓝[>] 0) (𝓝 0)
  success : Tendsto (fun h => h * Real.log ((t h).success h)) (𝓝[>] 0) (𝓝 0)
  center : Tendsto (fun h => (t h).full) (𝓝[>] 0) (𝓝 α)
  controls : ∀ᶠ h in 𝓝[>] 0,
    Packet.Controls (screen b ρ α (ε h) (t h).sectionSet) h (ε h) ((t h).packet h)

theorem calibrate {α : Labels} (ha : Packet.Balanced α) :
    ∃ (t : ℝ → Tile) (ε : ℝ → ℝ), Calibrated b ρ α t ε := by
  obtain ⟨D,hD⟩ := exists_seq_tendsto (atTop : Filter (Finset Site))
  have step (n : ℕ) : ∃ t : Tile, D n ⊆ t.sectionSet ∧
      Packet.Fits t.z (screen b ρ α (tolerance n) t.sectionSet) := by
    obtain ⟨S,hs,z,hz,he⟩ := ((eventually_ge_atTop (D n)).and
      (screen_fits b ρ ha (tolerance_pos n))).exists
    exact ⟨⟨S,z,hz⟩,hs,he⟩
  choose u hs hf using step
  have hu : Tendsto (fun n => (u n).sectionSet) atTop atTop := tendsto_atTop_mono hs hD
  let P : ℝ → ℕ → Prop := fun h n =>
    dist (h * Real.log ((u n).success h)) 0 < tolerance n ∧
    Packet.Controls (screen b ρ α (tolerance n) (u n).sectionSet) h (tolerance n) ((u n).packet h)
  have hp (n : ℕ) : ∀ᶠ h in 𝓝[>] 0, P h n :=
    (Metric.tendsto_nhds.mp (Packet.subexponential (u n).valid) _ (tolerance_pos n)).and
      (Packet.finite (u n).valid (hf n) (tolerance_pos n))

  obtain ⟨N,hN,hP⟩ := Packet.choose_level P hp
  have ht := tolerance_zero.comp hN
  refine ⟨fun h => u (N h),fun h => tolerance (N h),
    ⟨hu.comp hN,ht,?_,?_,hP.mono (fun _ h => h.2)⟩⟩
  · rw [Metric.tendsto_nhds]
    intro η hη
    filter_upwards [hP,ht.eventually (gt_mem_nhds hη)] with h hh htol using hh.1.trans htol
  intro U hU
  change ∀ᶠ h in 𝓝[>] 0, (u (N h)).full ∈ U
  obtain ⟨T,r,hr,he⟩ := screen_shrink b ρ α hU
  filter_upwards [(hu.comp hN).eventually (eventually_ge_atTop T),
    ht.eventually (gt_mem_nhds hr)] with h hS hd
  obtain ⟨δ,hδ,he'⟩ := hf (N h)
  exact he _ hS _ hd.le (he' _ ((u (N h)).mem_cylinder hδ))

variable {b ρ} {α : Labels} {t : ℝ → Tile} {ε : ℝ → ℝ}

theorem Calibrated.initialized (hc : Calibrated b ρ α t ε) :
    Packet.Initialized α (fun h => (t h).packet h) := by
  refine ⟨fun h _ => (t h).prepared h,?_⟩
  intro U hU η hη
  obtain ⟨T,r,hr,he⟩ := screen_shrink b ρ α hU
  filter_upwards [hc.active.eventually (eventually_ge_atTop T),
    hc.small.eventually (gt_mem_nhds hr),hc.small.eventually (gt_mem_nhds hη),
    hc.controls] with h hS hd hn hC
  exact hC.mono (he _ hS _ hd.le) hn.le

theorem Calibrated.controlled (hc : Calibrated b ρ α t ε) {R : ℝ} (hr : 0 < R) :
    ∀ᶠ h in 𝓝[>] 0, (sample ((t h).packet h) h).real
      (orbitTest b ρ (t h).sectionSet R (rawQ b ρ 1 α) (rawP b ρ 1 α))ᶜ ≤ ε h := by
  filter_upwards [hc.small.eventually (gt_mem_nhds hr),hc.controls] with h hd he
  apply sample_control b ρ he
  refine Subset.trans ?_ (screen_orbit b ρ α hr _)
  intro z hz j
  exact (hz j).trans_le (mul_le_mul_of_nonneg_right hd.le
    (le_min zero_le_one (aperture_pos b ρ _).le))

#print axioms calibrate
#print axioms Calibrated.initialized
#print axioms Calibrated.controlled

end ADM.Quantum.AntiWick.Infinite.Shell
