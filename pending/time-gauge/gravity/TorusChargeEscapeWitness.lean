import TorusChargeEscape

/-! # A unit-power counterexample to balance as a consequence of localization -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet
open Filter TorusSpace
open scoped Topology InnerProductSpace
open LatticeCharge (Site)
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

namespace Escape

/-- Just the positive sign of the first polarization at the unit axis. -/
def oneWave (j : I) : Labels := Pi.single (Sum.inr (axis j, true) : AllMode) 1

theorem oneWave_charge (j : I) : HasSum (paired (oneWave j) j) 1 := by
  have hs (i : Site) (hi : i ∉ ({axis j} : Finset Site)) : paired (oneWave j) j i = 0 := by
    have hn : i ≠ axis j := fun h => hi (Finset.mem_singleton.mpr h)
    simp [paired, oneWave, hn]
  have he : ∑ i ∈ ({axis j} : Finset Site), paired (oneWave j) j i = 1 := by
    simp [paired, oneWave, Pi.single_apply, axis]
  exact he ▸ hasSum_sum_of_ne_finset_zero (s := {axis j}) (f := paired (oneWave j) j) hs

end Escape

open Escape

/-- The paired charge actually sums to one in direction j. Nevertheless
every occupied coefficient is exactly neutral and obeys the endpoint cap
for all sufficiently small positive h. -/
theorem unbalanced_endpoint (j : I) :
    SquareSummable (oneWave j) ∧ power (oneWave j) = 1 ∧ ¬ Balanced (oneWave j) ∧
      ∃ ψ : ℝ → ↥neutral, Localized (oneWave j) ψ ∧
        (∀ h, ψ h ∈ TorusAtlas.Clip.Boundary.particles) ∧
        (∀ h, ⟪vacuum, ψ h⟫_ℂ = 0) ∧
        (∀ᶠ h : ℝ in 𝓝[>] 0, ∀ μ, (ψ h).val μ ≠ 0 → (μ.card : ℝ) * h ≤ 1) := by
  let i : AllMode := .inr (axis j, true)
  have hs (k : AllMode) (hk : k ∉ ({i} : Finset AllMode)) : oneWave j k = 0 := by
    exact Pi.single_eq_of_ne (show k ≠ i from fun h => hk (Finset.mem_singleton.mpr h)) _
  have hi : oneWave j i = 1 := Pi.single_eq_same _ _
  have hn : oneWave j ≠ 0 := fun h => one_ne_zero (hi.symm.trans (congrFun h i))
  have hp : power (oneWave j) = 1 := by
    rw [Capped.power_eq_sum hs, Finset.sum_singleton, hi, norm_one, one_pow]
  have ha := Capped.squareSummable hs
  obtain ⟨ψ, hl, hf, hv, hc⟩ := exists_endpoint_packet _ ha
  rw [hp] at hc
  exact ⟨ha, hp, fun hb => one_ne_zero ((oneWave_charge j).unique (hb j)),
    ψ, hl, hf, hv hn, hc⟩

#print axioms Escape.oneWave_charge
#print axioms unbalanced_endpoint
end ADM.Quantum.AntiWick.Infinite.Packet
