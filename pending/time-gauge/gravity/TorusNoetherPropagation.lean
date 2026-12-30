import TorusNoetherTorque

/-! # Residual constraint propagation from a single slice

No regularity in time beyond differentiability in the chart is needed here.
The initial slice may be an endpoint with only a continuous trace.
-/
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

open Homogeneous (Rate)
variable {U : Set ℝ} {t : ℝ}

/-- All components of the canonical equations in the atlas ball. -/
def HamiltonOn (u : Atlas s c) (γ : ℝ → State) (U : Set ℝ) : Prop :=
  ∀ r ∈ U, Ball s u.t (γ r) ∧ ∃ v, HasDerivAt γ v r ∧ Rate u (γ r) v

theorem HamiltonOn.conserved (h : HamiltonOn u γ U) (ho : IsOpen U)
    (hc : IsPreconnected U) (ht : t ∈ U) (hτ : τ ∈ U) :
    u.charge (γ t) = u.charge (γ τ) := by
  funext j
  have hD (r : ℝ) (hr : r ∈ U) : HasDerivAt (fun y => u.charge (γ y) j) 0 r := by
    obtain ⟨hd,v,hv,hR⟩ := h r hr
    exact charge_derivative hd hv hR j
  exact ho.is_const_of_deriv_eq_zero hc
    (fun r hr => (hD r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (hD r hr).deriv) ht hτ

theorem HamiltonOn.conserved_trace (h : HamiltonOn u γ U) (ho : IsOpen U)
    (hc : IsPreconnected U) (hτ : τ ∈ closure U) (hi : Ball s u.t (γ τ))
    (hγ : ContinuousWithinAt γ U τ) (ht : t ∈ U) :
    u.charge (γ t) = u.charge (γ τ) := by
  haveI : (𝓝[U] τ).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hτ
  funext j
  rw [charge_moment hi j]
  have hm : ContinuousWithinAt (fun r => moment j (γ r).2) U τ :=
    ((moment_bounded j).continuous.tendsto (γ τ).2).comp hγ.snd.tendsto
  refine tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds hm ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (congrFun (h.conserved ho hc ht hr) j).trans (charge_moment (h r hr).1 j)

theorem HamiltonOn.vacuum_iff (h : HamiltonOn u γ U) (ho : IsOpen U)
    (hc : IsPreconnected U) (hτ : τ ∈ closure U) (hi : Ball s u.t (γ τ))
    (hγ : ContinuousWithinAt γ U τ) (ht : t ∈ U) :
    LatticeExact.Vacuum c (u.z (γ t)) (u.W (γ t)) ↔
      LatticeExact.Vacuum c (u.z (γ τ)) (u.W (γ τ)) := by
  rw [u.vacuum_iff (h t ht).1,u.vacuum_iff hi,h.conserved_trace ho hc hτ hi hγ ht]

#print axioms HamiltonOn.conserved
#print axioms HamiltonOn.conserved_trace
#print axioms HamiltonOn.vacuum_iff

end ADM.Quantum.TorusAtlas.Noether
