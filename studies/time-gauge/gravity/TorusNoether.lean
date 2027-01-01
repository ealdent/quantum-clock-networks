import TorusNoetherPropagation

/-! # A single constrained slice suffices for the full spacetime equations -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Noether
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000
open LatticeCharge (Site Data idx angular)
open LatticeAtlas (Sequence coefficient site envelope loss lighter envelope_pos)
open TensorForm (Index)
open TorusMetric
variable {s c : ℝ} {u : Atlas s c} {d v : State} {S : Finset Site}
  {γ : ℝ → State} {τ : ℝ}

open Homogeneous (ADMAt Tangent)
variable {U : Set ℝ} {t : ℝ}

theorem HamiltonOn.adm (h : HamiltonOn u γ U) (b : Gauge u) (ho : IsOpen U)
    (hc : IsPreconnected U) (hs : ContDiffOn ℝ ∞ γ U)
    (hτ : τ ∈ closure U) (hi : Ball s u.t (γ τ)) (hγ : ContinuousWithinAt γ U τ)
    (hv : LatticeExact.Vacuum c (u.z (γ τ)) (u.W (γ τ))) (ht : t ∈ U) :
    ADMAt b γ t := by
  obtain ⟨hd,v,hdv,hR⟩ := h t ht
  apply Homogeneous.adm_of_rate b hd (hs.contDiffAt (ho.mem_nhds ht)) hdv _ hR
  filter_upwards [ho.mem_nhds ht] with r hr
  exact (h.vacuum_iff ho hc hτ hi hγ hr).mpr hv

/-- Einstein's equation throughout the open interval. The vacuum condition
is imposed only at τ, which can be an endpoint of the interval. -/
theorem HamiltonOn.einstein (h : HamiltonOn u γ U) (b : Gauge u) (ho : IsOpen U)
    (hc : IsPreconnected U) (hs : ContDiffOn ℝ ∞ γ U)
    (hτ : τ ∈ closure U) (hi : Ball s u.t (γ τ)) (hγ : ContinuousWithinAt γ U τ)
    (hv : LatticeExact.Vacuum c (u.z (γ τ)) (u.W (γ τ))) (ht : t ∈ U)
    (p : Point) (v w : Tangent) :
    Spacetime.Geometry.ricci b γ t p v w = 3*c^2/16 * Homogeneous.line b (γ t) p v w := by
  apply Spacetime.Geometry.einstein
  filter_upwards [ho.mem_nhds ht] with r hr
  exact h.adm b ho hc hs hτ hi hγ hv hr

/-- In the interior even the initial Ball and continuity hypotheses
follow from the equations. Only three charge values are needed. -/
theorem HamiltonOn.of_charge (h : HamiltonOn u γ U) (b : Gauge u) (ho : IsOpen U)
    (hc : IsPreconnected U) (hs : ContDiffOn ℝ ∞ γ U)
    (hτ : τ ∈ U) (hv : u.charge (γ τ) = 0) (ht : t ∈ U)
    (p : Point) (v w : Tangent) :
    Spacetime.Geometry.ricci b γ t p v w = 3*c^2/16 * Homogeneous.line b (γ t) p v w :=
  h.einstein b ho hc hs (subset_closure hτ) (h τ hτ).1 (hs.continuousOn τ hτ)
    ((u.vacuum_iff (h τ hτ).1).mpr hv) ht p v w

#print axioms HamiltonOn.adm
#print axioms HamiltonOn.einstein
#print axioms HamiltonOn.of_charge

end ADM.Quantum.TorusAtlas.Noether
