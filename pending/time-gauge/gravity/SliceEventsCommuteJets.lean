import SliceEventsCommuteBase
import SliceEndpointReconstructBase
import SliceMeanBase

/-! # Fixed-event first variations determine the metric and signed normal -/
noncomputable section
namespace ADM.Slice.Events
open Pair ContinuousMeter Filter Set
open scoped Topology
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1400000

variable {Ω E : Type} [TopologicalSpace Ω] [CompactSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {F : Ω → Frame} {D : Readout Ω E} {z w : Jet} {B : Op E}

variable {ξ η : Ω} (H : SmoothFamily F) (hz : z ∈ Multi.common F)

include H hz in
omit [CompactSpace Ω] in
theorem normal_local (μ : V →L[ℝ] ℝ) : LocalAt F z (N F μ z) := by
  intro ξ η he
  rw [H.N_apply μ hz,H.N_apply μ hz,(Prod.mk.inj he).2]

omit [CompactSpace Ω] in
theorem tangent_local (μ : V →L[ℝ] ℝ) (L : J) :
    LocalAt F z (H.dN μ hz (0,L)) := by
  intro ξ η he
  obtain ⟨hg,hn⟩ := Prod.mk.inj he
  rw [H.dN_apply,H.dN_apply,(F ξ).dn_vertical (hz ξ),(F η).dn_vertical (hz η),
    Endpoint.up_of_metric (hz ξ) (hz η) hg,hg,hn]

private theorem eq_pairing {v w : V} (h : ∀ μ : V →L[ℝ] ℝ, μ v = μ w) : v = w :=
  Prod.ext (h (ContinuousLinearMap.fst ℝ ℝ X))
    (funext fun i => h ((ContinuousLinearMap.proj i : Cov).comp (ContinuousLinearMap.snd ℝ ℝ X)))

omit [CompactSpace Ω] in
/-- The value distinguishes the normal, including orientation. An infinitesimal
tilt along that normal then distinguishes the induced inverse metric. -/
theorem metric_normal
    (hn : ∀ μ : V →L[ℝ] ℝ, N F μ z ξ = N F μ z η)
    (hd : ∀ (μ : V →L[ℝ] ℝ) (L : J), H.dN μ hz (0,L) ξ = H.dN μ hz (0,L) η) :
    ((F ξ).g z.1,(F ξ).n z) = ((F η).g z.1,(F η).n z) := by
  have he : (F ξ).n z = (F η).n z := by
    apply eq_pairing
    intro μ
    simpa only [H.N_apply μ hz] using hn μ
  refine Prod.ext (Cone.recover_normal (hz ξ) (hz η) he ?_) he
  intro l _
  have ht := hd (l.comp (Cone.pull (F ξ) z)) (l.smulRight ((F ξ).n z))
  rw [H.dN_apply,H.dN_apply,(F ξ).dn_tilt (hz ξ),he,
    (F η).dn_tilt (hz η),ContinuousLinearMap.comp_apply,Cone.pull_space (hz ξ),
    ContinuousLinearMap.comp_apply,Cone.pull_space (hz ξ)] at ht
  exact ht

/-- Norm differentiation requires no control of the readout at other events. -/
theorem tangent_commute (hc : ∀ᶠ L in 𝓝 z.2, ∀ μ : V →L[ℝ] ℝ,
      Commute B (D.avg (N F μ (z.1,L)))) (μ : V →L[ℝ] ℝ) (L : J) :
    Commute B (D.avg (H.dN μ hz (0,L))) := by
  have hl : HasDerivAt (fun t : ℝ => z.2 + t • L) L 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const L).const_add z.2
  have ht : Tendsto (fun t : ℝ => z.2 + t • L) (𝓝 0) (𝓝 z.2) := by
    simpa only [zero_smul,add_zero] using hl.continuousAt.tendsto
  have hd := H.deriv_N μ ((hasDerivAt_const (0:ℝ) z.1).prodMk hl)
    (by simp) hz (u:=H.dN μ hz (0,L)) (fun _ => rfl)
  exact commute_derivative (D.avg.hasFDerivAt.comp_hasDerivAt 0 hd)
    ((ht.eventually hc).mono fun _ h => h μ)

#print axioms normal_local
#print axioms tangent_local
#print axioms metric_normal
#print axioms tangent_commute
end ADM.Slice.Events
