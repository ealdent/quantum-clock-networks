import SliceWeylUniformFinite

/-! # If all individual outputs agree, a single scalar works on the whole basis. -/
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

def comparisons (J : Space →ₗᵢ[ℂ] Space) (t : ℝ) : Set ℂ :=
  {z | ∃ v : ↥finiteEnergy, ‖v‖ = 1 ∧ ⟪J (flow t v.val),flow t (J v.val)⟫_ℂ = z}

theorem comparisons_nonempty (J : Space →ₗᵢ[ℂ] Space) (t : ℝ) :
    (comparisons J t).Nonempty := by
  let w : ↥finiteEnergy := ⟨Escape.tick,atom_finite _ _⟩
  exact ⟨_,w,Escape.tick_norm,rfl⟩

theorem disk_tests (J : Space →ₗᵢ[ℂ] Space) (t : ℝ) {e : ℝ} (he : 0 < e)
    (hc : Convex ℝ (comparisons J t)) (hd : ∀ z ∈ comparisons J t, e ≤ ‖z‖) :
    ∃ p : ℂ, t ∈ tests J (Real.sqrt (1-e^2)) p := by
  obtain ⟨p,hp,hq⟩ := support_disk (comparisons_nonempty J t) hc hd
  refine ⟨p,?_⟩
  intro μ hm
  let v := Line.atom μ hm
  have hu : ‖v‖ = 1 := atom_norm hm
  have hval : ⟪J (flow t v),flow t (J v)⟫_ℂ ∈ comparisons J t :=
    ⟨⟨v,atom_finite μ hm⟩,hu,rfl⟩
  have h := common_scalar (x:=J (flow t v)) (y:=flow t (J v)) (by rw [J.norm_map,Line.flow_norm,hu])
    (by rw [Line.flow_norm,J.norm_map,hu]) he hp (hq _ hval)
  have hf : flow t v = Escape.tone (total μ) t • v := Line.atom_flow hm t
  rw [hf,map_smul,smul_smul] at h
  exact h

theorem conflict (J : Space →ₗᵢ[ℂ] Space) (hn : ∀ x, toAmbient (J x) ∈ neutral)
    (hc : ∀ t, Convex ℝ (comparisons J t)) {l r e : ℝ} (hl : l < r) (he : 0 < e) :
    ∃ t ∈ Icc l r, ∃ z ∈ comparisons J t, ‖z‖ < e := by
  by_contra! ho
  have h : ∀ t ∈ Icc l r, ∃ p : ℂ, t ∈ tests J (Real.sqrt (1-e^2)) p :=
    fun t ht => disk_tests J t he (hc t) (ho t ht)
  choose! z hz using h
  have hr := scalar_floor J hn hl (Real.sqrt_nonneg _) z hz
  have hs := pow_le_pow_left₀ zero_le_one hr 2
  rw [Real.sq_sqrt'] at hs
  have hq : max (1-e^2) 0 < 1 := max_lt (by nlinarith) zero_lt_one
  linarith

#print axioms comparisons_nonempty
#print axioms disk_tests
#print axioms conflict

end Tidal.Fock.Thermal

end ADM.Slice
