import TorusSectorComparison

/-! # Every fixed radial readout sees the same limiting law in both representations -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet.Sector
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace
open MeasureTheory Charge
open TorusAtlas.Clip.Defect (Escaped limitFilter Concentrated large_sections small_h)
open TorusQuantum (Mode)
variable {K : Set Labels} {ψ : ℝ → ↥neutral} {x : ↥neutral} {h C B : ℝ}

variable {ι : Type} [Fintype ι] (F : ι → AllMode)
variable (g : Band ι) {ε d : ℝ}

theorem radial_limit (hc : IsCompact K) (hp : Supported K ψ) :
    Tendsto (fun h => (g.read F).eval ψ h - sampled F g h (ψ h)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨M,_,hM⟩ := bound_exists F hc
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨δ,hδ,hu⟩ := g.smooth_bound (show 0 < ε/3 by positivity) M
  have hzero : Tendsto (fun h : ℝ => h/δ^2 * (Fintype.card ι : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_div,zero_mul] using
      (((tendsto_id : Tendsto (fun h : ℝ => h) (𝓝 0) (𝓝 0)).mono_left
        nhdsWithin_le_nhds).div_const (δ^2)).mul_const (Fintype.card ι : ℝ)
  have ht : 0 < ε/3 := by positivity
  filter_upwards [self_mem_nhdsWithin,(excess_small F hp hM).eventually (gt_mem_nhds ht),
    hzero.eventually (gt_mem_nhds ht)] with h hh h1 h2
  rw [Real.dist_eq,sub_zero]
  refine (compare F g ht hδ hu (le_of_lt hh) (hp.unit h hh)).trans_lt ?_
  change husimi (ψ h) h ((excess ι M).read F).f < ε/3 at h1
  linarith only [h1,h2]

theorem by_sections {f : Finset Site → ℝ → ℝ}
    (hs : ∀ S, Tendsto (f S) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun p => f p.1 p.2) limitFilter (𝓝 0) := by
  intro U hU
  exact eventually_curry_iff.mpr (Eventually.of_forall fun S => (hs S).eventually hU)

#print axioms radial_limit
#print axioms by_sections

end ADM.Quantum.AntiWick.Infinite.Packet.Sector
