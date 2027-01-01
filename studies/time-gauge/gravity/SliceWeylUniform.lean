import SliceWeylUniformPatch

/-! # An order-one obstruction to uniform simulation, even with arbitrary common scalar. -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Tidal.Fock.Thermal
open WaveSharp (phase phase_norm phase_add phase_neg)
open Quantum.AntiWick.Infinite (neutral)
open scoped InnerProduct Real
set_option maxHeartbeats 1500000
set_option maxRecDepth 3200
open WaveSharp (Momentum)

variable {l r b a : ℝ}

/-- It is enough to test the occupation basis, with no regularity on the common scalar. -/
theorem lower (J : Space →ₗᵢ[ℂ] Space) (hn : ∀ x, toAmbient (J x) ∈ neutral)
    (hl : l < r) (ha : 0 ≤ a) (hb : 0 ≤ b) (z : ℝ → ℂ)
    (hz : ∀ t ∈ Icc l r, a ≤ ‖z t‖) (ht : ∀ t ∈ Icc l r, t ∈ tests J b (z t)) :
    1 + a^2 ≤ b^2 := by
  by_contra! he
  have hb' : b < Real.sqrt (1+a^2) := (Real.lt_sqrt hb).mpr he
  obtain ⟨c,hc,u,w,hu,hw⟩ := compact_patch hl hz ht
    (half_pos (sub_pos.mpr hb'))
  have ht' : 0 ≤ b + (Real.sqrt (1+a^2)-b)/2 := by linarith
  have hg : (b + (Real.sqrt (1+a^2)-b)/2)^2 < 1 + ‖c‖^2 := by
    have h1 := Real.sq_sqrt (show 0 ≤ 1+a^2 by positivity)
    nlinarith [sq_nonneg (Real.sqrt (1+a^2) - b),pow_le_pow_left₀ ha hc 2]
  obtain ⟨M,d,_,hd,hM⟩ := window_mass hu ht' hg
  obtain ⟨B,hB⟩ := scarce M hd
  apply hB.not_ge
  apply count J hn B M d
  intro μ hm
  exact hM _ _ (by rw [J.norm_map,atom_norm]) (fun t ht => hw ht μ hm)

theorem phase_floor (J : Space →ₗᵢ[ℂ] Space) (hn : ∀ x, toAmbient (J x) ∈ neutral)
    (hl : l < r) (hb : 0 ≤ b) (z : ℝ → ℂ) (hz : ∀ t ∈ Icc l r, ‖z t‖ = 1)
    (ht : ∀ t ∈ Icc l r, t ∈ tests J b (z t)) : Real.sqrt 2 ≤ b := by
  apply (Real.sqrt_le_iff.mpr ⟨hb,?_⟩)
  have h := lower J hn hl zero_le_one hb z (fun t hu => (hz t hu).ge) ht
  norm_num at h
  exact h

theorem scalar_floor (J : Space →ₗᵢ[ℂ] Space) (hn : ∀ x, toAmbient (J x) ∈ neutral)
    (hl : l < r) (hb : 0 ≤ b) (z : ℝ → ℂ)
    (ht : ∀ t ∈ Icc l r, t ∈ tests J b (z t)) : 1 ≤ b := by
  nlinarith [lower J hn hl le_rfl hb z (fun _ _ => norm_nonneg _) ht]

#print axioms lower
#print axioms phase_floor
#print axioms scalar_floor

end Tidal.Fock.Thermal

end ADM.Slice
