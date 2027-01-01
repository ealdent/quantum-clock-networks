import SliceLoopStateCompact

/-! # From a translated graph vector to a compact set of inputs -/
noncomputable section
namespace ADM.Slice.Holonomy.State
open Pair Filter Set
open ContinuousMeter (Readout SmoothFamily)
open LocalAction.Torus (EU Periodic spatial chord chord_nonneg)
open Events (component component_local)
open Reduction (Fixed Moves Response)
open ContinuousLinearMap (adjoint)
open scoped Topology ContDiff InnerProductSpace InnerProduct Real
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4200
set_option maxHeartbeats 1800000

variable {E W Ω : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  [TopologicalSpace Ω] [CompactSpace Ω]
  {F : Ω → Frame} {M : Surface → X → Readout Ω E} {T : Transport E}
  {O B : Surface} {h b k R r t c D σ : ℝ} {x y z v w : X}
  {ξ : W} {u : E} {G : ℝ → Op W} {U : Set W} {J : W →ₗᵢ[ℂ] E} {τ : X → (E →ₗᵢ[ℂ] E)}

open Endpoint.TwoSite (periodic)

variable {D' : Type} [NormedAddCommGroup D'] [NormedSpace ℂ D'] [CompleteSpace D']
  {ι : D' →L[ℂ] E} {P : X → Op E}

omit [CompleteSpace E] [TopologicalSpace Ω] [CompactSpace Ω] in
/-- Only the translate orbit of P(0)u needs a continuous lift to the
stronger domain. Neither P nor the shifts have to preserve all of it. -/
theorem Orbit.small (m : Orbit τ P u)
    (hT : ∀ v : D', Small T F r {ι v}) (hu : u ∈ range ι)
    (hp : periodic (fun z => τ z (P 0 u)))
    {Y : X → D'} (hc : ContinuousOn Y slopeBox)
    (hy : ∀ z ∈ slopeBox, ι (Y z) = τ z (P 0 u)) :
    Small T F r (cloud P u) := by
  obtain ⟨a,ha⟩ := hu
  have hk := ((show IsCompact slopeBox from isCompact_Icc).image_of_continuousOn hc).insert a
  apply (Small.compact hT hk).mono
  have hq : ∀ z, τ z (P 0 u) ∈ ι '' (insert a (Y '' slopeBox)) := by
    apply LocalAction.Torus.of_box
    · intro j z
      exact congrArg (fun b => b ∈ ι '' (insert a (Y '' slopeBox))) (hp j z)
    · exact fun z hz => ⟨Y z,Or.inr ⟨z,hz,rfl⟩,hy z hz⟩
  rintro _ (rfl|⟨z,rfl⟩)
  · exact ⟨a,Or.inl rfl,ha⟩
  · simpa only [m z 0,add_zero] using hq z

omit [CompleteSpace E] [TopologicalSpace Ω] [CompactSpace Ω] in
theorem Orbit.strong (m : Orbit τ P u) (ha : horizontal r ∈ EU F spatial)
    (hT : ∀ v : D', StrongTime T F r {ι v}) (hu : u ∈ range ι)
    (hp : periodic (fun z => τ z (P 0 u)))
    {Y : X → D'} (hc : ContinuousOn Y slopeBox)
    (hy : ∀ z ∈ slopeBox, ι (Y z) = τ z (P 0 u)) :
    Small T F r (cloud P u) :=
  m.small (fun v => (hT v).small ha) hu hp hc hy

/-- A simple explicit choice of the loop coefficient, leaving room for
the sites in the excluded ball. -/
theorem consequence (p : Patch F T M v w b k R) (H : SmoothFamily F)
    (hp : Periodic F spatial) (hr : |r-b| < k) (q : Fixed J τ)
    (m : Orbit τ (observed F T M v w r r) (J ξ))
    (hx : compress J (observed F T M v w r r x) ξ = G r ξ)
    (hc : 0 < c) (hsk : LocalForm.sensitive G (c*‖ξ‖^2) ξ r) :
    (∃ α L : ℝ, 0 < α ∧ 0 < L ∧ ∀ᶠ t : ℝ in 𝓝[≠] r,
      ∀ y, compress J (observed F T M v w r t y) ξ = G t ξ →
      Witness F T M v w r t (J ξ) y α L (c/(4*R*(1+R)))) ∧
    (Small T F r (cloud (observed F T M v w r r) (J ξ)) →
      ∀ η : ℝ, 2*R*η < c → ∀ᶠ t : ℝ in 𝓝[≠] r, ∀ y,
        η*‖ξ‖*|t-r| < ‖compress J (observed F T M v w r t y) ξ - G t ξ‖) := by
  have hR := p.size
  refine ⟨shrinking p H hp hr q m hx hsk (by positivity) ?_,
    fun hT _ hη => hT.price p H hp hr q m hx hsk hη⟩
  rw [← mul_div_assoc]
  apply (div_lt_iff₀ (by positivity)).mpr
  have := mul_pos (mul_pos hR (add_pos zero_lt_one hR)) hc
  linarith only [this]

#print axioms Orbit.strong
#print axioms consequence
end ADM.Slice.Holonomy.State
