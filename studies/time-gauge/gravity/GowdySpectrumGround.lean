import GowdySpectrumDiagonal

/-!
# A normalizable physical ground state

The implementing unitary maps the reference vector of the diagonal
problem to a physical eigenstate at the previously proved lower bound.
-/
noncomputable section
namespace ADM.Gowdy.Operator.Spectrum
open MeasureTheory Weyl Physical Renorm Product Filter UV
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2048

namespace Strict
variable {A : Prescription} (h : Strict A)

theorem normal_mass : Regular.mass h.normal = bottom A := by
  simp only [Regular.mass,normal,diagonal_mean,bottom,offset,tsum_mul_left]

theorem normal_vacuum : h.normal.act rest = (bottom A:ℂ) • gen rest := by
  apply Regular.test_inner
  intro w
  obtain ⟨N,hN⟩ := w.property
  rw [Regular.act_entry h.normal w rest hN (fun _ _ => rfl),h.normal_mass,inner_smul_right]
  have e (i : ℕ) : Regular.entry (h.normal.F i) (w.val i) (rest.val i) = 0 := by
    change Regular.entry (diagonal (A.F i)) (w.val i) origin = 0
    simp [Regular.entry,Regular.overlap_zero]
  simp only [e,Finset.sum_const_zero,add_zero]

theorem normal_ground : (Physical.vacuum,(edge A:ℂ) • Physical.vacuum) ∈ h.normal.metricMean.graph := by
  rw [h.normal.metric_graph,h.normal.physical_graph,h.normal.mem_physicalGraph]
  have ep : period * (edge A:ℂ) = (bottom A:ℂ) := by
    rw [edge,Complex.ofReal_div,← period_eq,mul_div_cancel₀ _ period_ne]
  change (vacuumKet,period • ((edge A:ℂ) • vacuumKet)) ∈ h.normal.graph
  rw [smul_smul,ep,←gen_rest,←h.normal_vacuum]
  exact h.normal.graph_gen rest

def ground : fixed := h.physicalBasis Physical.vacuum

theorem ground_unit : ‖h.ground‖ = 1 := (h.physicalBasis.norm_map _).trans Physical.unit

theorem ground_graph : (h.ground,(edge A:ℂ) • h.ground) ∈ A.metricMean.graph := by
  rw [ground,← map_smul,h.metric_diagonal]
  exact h.normal_ground

include h in
theorem attains :
    ∃ x : A.metricMean.domain, ‖x.val‖ = 1 ∧ A.metricMean x = (edge A:ℂ) • x.val := by
  obtain ⟨x,hx,he⟩ := A.metricMean.mem_graph_iff.mp h.ground_graph
  change x.val = h.ground at hx
  exact ⟨x,by rw [hx,h.ground_unit],by rw [hx]; exact he⟩

end Strict

theorem spectral_floor {s a t : ℝ} (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) (hat : a < t) :
    let A := accumulated hs ha ht
    IsSelfAdjoint A.metricMean ∧
    (∀ x : A.metricMean.domain, edge A * ‖x.val‖^2 ≤ (⟪x.val,A.metricMean x⟫_ℂ).re) ∧
    ∃ x : A.metricMean.domain, ‖x.val‖ = 1 ∧ A.metricMean x = (edge A:ℂ) • x.val :=
  ⟨metric_selfAdjoint _,metric_lower (forward hs ha ht hat),(strict hs ha ht hat).attains⟩

#print axioms Strict.ground_unit
#print axioms Strict.ground_graph
#print axioms spectral_floor
end ADM.Gowdy.Operator.Spectrum
