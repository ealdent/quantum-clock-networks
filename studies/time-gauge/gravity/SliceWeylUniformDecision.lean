import SliceWeylUniformConflict

/-! # A finite-energy pure input and one projection in the physical Hilbert space. -/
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

open Branch.Coherent (select select_born select_projection)

def intended (J : Space →ₗᵢ[ℂ] Space) (hn : ∀ x, toAmbient (J x) ∈ neutral)
    (t : ℝ) (v : Space) : ↥neutral := ⟨toAmbient (J (flow t v)),hn _⟩

def actual (J : Space →ₗᵢ[ℂ] Space) (hn : ∀ x, toAmbient (J x) ∈ neutral)
    (t : ℝ) (v : Space) : ↥neutral := ⟨toAmbient (flow t (J v)),ambient_neutral_flow t (hn v)⟩

theorem distinguish (J : Space →ₗᵢ[ℂ] Space) (hn : ∀ x, toAmbient (J x) ∈ neutral)
    (hc : ∀ t, Convex ℝ (comparisons J t)) {l r e : ℝ} (hl : l < r) (he : 0 < e) :
    ∃ t ∈ Icc l r, ∃ (v : Space) (B : ℝ), Reserve.supported (Reserve.band B) v ∧
      ‖v‖ = 1 ∧ ‖actual J hn t v‖ = 1 ∧ ‖intended J hn t v‖ = 1 ∧
      ∃ P : Pair.Op ↥neutral, IsStarProjection P ∧
        Branch.born P (intended J hn t v) = 1 ∧ Branch.born P (actual J hn t v) < e := by
  obtain ⟨t,ht,z,⟨v,hv,rfl⟩,ho⟩ := conflict J hn hc hl (Real.sqrt_pos.mpr he)
  obtain ⟨B,hB⟩ := atom_finite_band v.property
  have hu : ‖v.val‖ = 1 := hv
  have hi : ‖intended J hn t v.val‖ = 1 := by
    change ‖toAmbient (J (flow t v.val))‖ = 1
    rw [toAmbient.norm_map,J.norm_map,Line.flow_norm,hu]
  have ha : ‖actual J hn t v.val‖ = 1 := by
    change ‖toAmbient (flow t (J v.val))‖ = 1
    rw [toAmbient.norm_map,Line.flow_norm,J.norm_map,hu]
  refine ⟨t,ht,v.val,B,hB,hu,ha,hi,_,select_projection hi,?_,?_⟩
  · rw [select_born hi,inner_self_eq_norm_sq_to_K,hi]
    norm_num
  · rw [select_born hi]
    change ‖⟪toAmbient (J (flow t v.val)),toAmbient (flow t (J v.val))⟫_ℂ‖^2 < e
    rw [toAmbient.inner_map_map]
    exact (Real.lt_sqrt (norm_nonneg _)).mp ho

#print axioms distinguish

end Tidal.Fock.Thermal

end ADM.Slice
