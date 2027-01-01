import TorusChargeEscapeCenters
import TorusShearPacket

/-! # Exact neutral packets localize at every label, with the endpoint cap in ℓ² -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet
open Filter
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

namespace Escape

/-- Pass from converging centers to a single localized family. Conditions
A hold at every parameter and E need only hold at all small positive ones.
The threshold may depend on the center and on the neighborhood. -/
theorem diagonal {α : Labels} {β : ℕ → Labels} (ht : Tendsto β atTop (𝓝 α))
    (A E : ℝ → ↥neutral → Prop)
    (hp : ∀ n, ∃ φ : ℝ → ↥neutral, Localized (β n) φ ∧
      (∀ h, A h (φ h)) ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, E h (φ h)) :
    ∃ ψ : ℝ → ↥neutral, Localized α ψ ∧
      (∀ h, A h (ψ h)) ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, E h (ψ h) := by
  choose φ hl ha he using hp
  obtain ⟨U, hU⟩ := (𝓝 α).exists_antitone_basis
  have step (n : ℕ) : ∃ k, U n ∈ 𝓝 (β k) := by
    obtain ⟨k, hk⟩ := (ht.eventually (interior_mem_nhds.mpr (hU.mem n))).exists
    exact ⟨k, mem_interior_iff_mem_nhds.mp hk⟩
  choose k hk using step
  let P : ℝ → ℕ → Prop := fun h n =>
    Controls (U n) h (tolerance n) (φ (k n) h) ∧ E h (φ (k n) h)
  have hP (n : ℕ) : ∀ᶠ h : ℝ in 𝓝[>] 0, P h n :=
    ((hl (k n)).control _ (hk n) _ (tolerance_pos n)).and (he (k n))
  obtain ⟨N, hN, hgood⟩ := choose_level P hP
  refine ⟨fun h => φ (k (N h)) h, ⟨fun h hh => (hl _).unit h hh, ?_⟩,
    fun h => ha _ h, hgood.mono fun _ hh => hh.2⟩
  intro V hV η hη
  obtain ⟨n, hn⟩ := hU.mem_iff.mp hV
  filter_upwards [hgood, hN.eventually (eventually_ge_atTop n),
    (tolerance_zero.comp hN).eventually (gt_mem_nhds hη)] with h hh hn' hη'
  exact hh.1.mono ((hU.2 hn').trans hn) (le_of_lt hη')

theorem vacuum_off {μ : AllOcc} (hμ : μ ≠ 0) : vacuum.val μ = 0 := by
  change basis AllMode 0 μ = 0
  rw [← basis_left, orthonormal_iff_ite.mp (basis AllMode).orthonormal, if_neg hμ]

theorem vacuum_endpoint :
    Localized 0 (fun _ => vacuum) ∧ vacuum ∈ TorusAtlas.Clip.Boundary.particles ∧
      ∀ (h : ℝ) μ, vacuum.val μ ≠ 0 → (μ.card : ℝ) * h ≤ power 0 := by
  refine ⟨vacuum_localized, ⟨{0}, fun μ hm =>
    vacuum_off (fun he => hm (Finset.mem_singleton.mpr he))⟩, ?_⟩
  intro h μ hμ
  have he : μ = 0 := by_contra fun hn => hμ (vacuum_off hn)
  simp [he, power]

end Escape

/-- Charge can be carried by modes escaping every fixed finite section.
One exact neutral family works for all invariant localization tests. It has
finite occupation support for each h, excludes the vacuum at nonzero targets,
and meets the target power cap whenever the target is square-summable. -/
theorem exists_escape_packet (α : Labels) :
    ∃ ψ : ℝ → ↥neutral, Localized α ψ ∧
      (∀ h, ψ h ∈ TorusAtlas.Clip.Boundary.particles) ∧
      (α ≠ 0 → ∀ h, ⟪vacuum, ψ h⟫_ℂ = 0) ∧
      (SquareSummable α → ∀ᶠ h : ℝ in 𝓝[>] 0,
        ∀ μ, (ψ h).val μ ≠ 0 → (μ.card : ℝ) * h ≤ power α) := by
  by_cases hn : α = 0
  · subst α
    obtain ⟨hl, hf, hc⟩ := Escape.vacuum_endpoint
    exact ⟨fun _ => vacuum, hl, fun _ => hf, fun h => (h rfl).elim,
      fun _ => Eventually.of_forall hc⟩
  obtain ⟨β, ht, hb⟩ := exists_balanced_approximation α
  let A : ℝ → ↥neutral → Prop := fun _ x =>
    x ∈ TorusAtlas.Clip.Boundary.particles ∧ ⟪vacuum, x⟫_ℂ = 0
  let E : ℝ → ↥neutral → Prop := fun h x =>
    SquareSummable α → ∀ μ, x.val μ ≠ 0 → (μ.card : ℝ) * h ≤ power α
  have step (n : ℕ) : ∃ φ : ℝ → ↥neutral, Localized (β n) φ ∧
      (∀ h, A h (φ h)) ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, E h (φ h) := by
    have hne : β n ≠ 0 := mt (hb n).zero_iff.mp hn
    obtain ⟨C, hc, hle⟩ : ∃ C : ℝ, power (β n) < C ∧ (SquareSummable α → C ≤ power α) := by
      by_cases ha : SquareSummable α
      · exact ⟨power α, (hb n).below ha hn, fun _ => le_rfl⟩
      · exact ⟨power (β n) + 1, lt_add_one _, fun h => (ha h).elim⟩
    obtain ⟨φ, hl, _, hv, hf, hcap⟩ := exists_capped_packet _ (β n) (hb n).balanced hne
      (hb n).support C hc
    exact ⟨φ, hl, fun h => ⟨hf h, hv h⟩,
      hcap.mono fun _ hcut ha μ hμ => (hcut μ hμ).trans (hle ha)⟩
  obtain ⟨ψ, hl, hA, hE⟩ := Escape.diagonal ht A E step
  exact ⟨ψ, hl, fun h => (hA h).1, fun _ h => (hA h).2, fun ha => hE.mono fun _ he => he ha⟩

/-- The hard cap is the exact endpoint, without a fixed excess budget. -/
theorem exists_endpoint_packet (α : Labels) (ha : SquareSummable α) :
    ∃ ψ : ℝ → ↥neutral, Localized α ψ ∧
      (∀ h, ψ h ∈ TorusAtlas.Clip.Boundary.particles) ∧
      (α ≠ 0 → ∀ h, ⟪vacuum, ψ h⟫_ℂ = 0) ∧
      (∀ᶠ h : ℝ in 𝓝[>] 0, ∀ μ, (ψ h).val μ ≠ 0 → (μ.card : ℝ) * h ≤ power α) := by
  obtain ⟨ψ, hl, hf, hv, hc⟩ := exists_escape_packet α
  exact ⟨ψ, hl, hf, hv, hc ha⟩

/-- Product-topology localization by neutral states requires no balance
assumption on the limiting label. -/
theorem exists_localized (α : Labels) : ∃ ψ : ℝ → ↥neutral, Localized α ψ := by
  obtain ⟨ψ, hl, _⟩ := exists_escape_packet α
  exact ⟨ψ, hl⟩

#print axioms Escape.diagonal
#print axioms Escape.vacuum_endpoint
#print axioms exists_escape_packet
#print axioms exists_endpoint_packet
#print axioms exists_localized
end ADM.Quantum.AntiWick.Infinite.Packet
