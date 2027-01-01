import TorusCappedPacketState
import TorusBoundaryFinite

/-! # Localized finite-particle states at nonzero balanced finite-mode centers -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet
open Filter
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

namespace Capped

theorem power_eq_sum {R : Finset AllMode} {α : Labels} (hs : ∀ i, i ∉ R → α i = 0) :
    power α = ∑ i ∈ R, ‖α i‖ ^ 2 :=
  (hasSum_sum_of_ne_finset_zero (s := R) (f := fun i => ‖α i‖ ^ 2)
    (fun i hi => by simp [hs i hi])).tsum_eq

/-- The finite window has the specified cutoff for all small positive h.
At other parameter values the family still consists of unit vectors. -/
theorem exists_window (R : Finset AllMode) (α : Labels)
    (hb : Balanced α) (hne : α ≠ 0) (hs : ∀ i, i ∉ R → α i = 0)
    (C : ℝ) (hC : power α < C) :
    ∃ (ψ : ℝ → ↥neutral) (N : ℝ → ℕ), Localized α ψ ∧
      (∀ h, ‖ψ h‖ = 1) ∧
      (∀ h μ, (ψ h).val μ ≠ 0 → μ ∈ window R (N h)) ∧
      ∀ᶠ h : ℝ in 𝓝[>] 0, N h = ⌊C / h⌋₊ := by
  have ha := squareSummable hs
  have hp := power_pos ha hne
  obtain ⟨t, ht, hu, hl⟩ := normalize_family (Fixed.localized ha hb) (raw_close ha hb hs hp hC)
  refine ⟨_, fun h => ⌊C / t h⌋₊, hl, hu, fun _ _ hμ => normalize_mem ha hμ, ?_⟩
  filter_upwards [ht] with h he
  rw [he, id_eq]

end Capped

/-- For any cap above the total intensity, one neutral family localizes
at the given center. Its occupations are positive and confined to R. -/
theorem exists_capped_packet (R : Finset AllMode) (α : Labels)
    (hb : Balanced α) (hne : α ≠ 0) (hs : ∀ i, i ∉ R → α i = 0)
    (C : ℝ) (hC : power α < C) :
    ∃ ψ : ℝ → ↥neutral, Localized α ψ ∧
      (∀ h μ, (ψ h).val μ ≠ 0 → 0 < μ.card ∧ ∀ i ∈ μ, i ∈ R) ∧
      (∀ h, ⟪vacuum, ψ h⟫_ℂ = 0) ∧
      (∀ h, ψ h ∈ TorusAtlas.Clip.Boundary.particles) ∧
      (∀ᶠ h : ℝ in 𝓝[>] 0, ∀ μ, (ψ h).val μ ≠ 0 → (μ.card : ℝ) * h ≤ C) := by
  obtain ⟨ψ, N, hl, _, hw, hn⟩ := Capped.exists_window R α hb hne hs C hC
  have he (h : ℝ) (μ : AllOcc) (hμ : (ψ h).val μ ≠ 0) := Capped.mem_window.mp (hw h μ hμ)
  refine ⟨ψ, hl, fun h μ hμ => ⟨(he h μ hμ).1, (he h μ hμ).2.1⟩, ?_, ?_, ?_⟩
  · intro h
    change ⟪basis AllMode 0, (ψ h).val⟫_ℂ = 0
    rw [basis_left]
    by_contra hμ
    exact (Multiset.card_pos.mp (he h 0 hμ).1) rfl
  · intro h
    refine ⟨Capped.window R (N h), fun μ hnμ => ?_⟩
    by_contra hμ
    exact hnμ (hw h μ hμ)
  · filter_upwards [self_mem_nhdsWithin, hn] with h hh hN μ hμ
    obtain ⟨hpos, _, hu⟩ := he h μ hμ
    rw [hN] at hu
    exact (le_div_iff₀ (show 0 < h from hh)).mp ((Nat.le_floor_iff' hpos.ne').mp hu)

#print axioms Capped.power_eq_sum
#print axioms Capped.exists_window
#print axioms exists_capped_packet
end ADM.Quantum.AntiWick.Infinite.Packet
