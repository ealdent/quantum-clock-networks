import SliceLoopStateTest

/-! # The vacuum response forces loop action on a fixed unit input -/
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

open Quantum
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open Motion (WaveBounds)
open AntiWick.Infinite (neutral)
open NeutralPoint (evolved)
open TorusSpace (axis)
variable {s c₀ a : ℝ} {u : Atlas s c₀}

/-- One physical unit vector works against all lifts, all sufficiently
close later times and all second sites. The starting time and h are fixed
before the choice of vector. No time differentiability of the lift is an
input to the first conclusion. -/
theorem vacuum (w : Window u a) (hb : WaveBounds u a) (β : ScaleTT.Frame)
    (ρ : TorusQuantum.Width) (H : SmoothFamily F) (hp : Periodic F spatial)
    (ha : horizontal b ∈ EU F spatial)
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] :
    ∃ C D k R : ℝ, 0 < C ∧ 0 < D ∧ 0 < k ∧ 0 < R ∧
    ∀ᶠ h : ℝ in 𝓝[>] 0,
    ∀ r : ℝ, |r-b| < k → |r| < D → ∀ U : Submodule ℂ ↥neutral, Dense (U : Set ↥neutral) →
    ∃ ξ ∈ U, ‖ξ‖ = 1 ∧
    ∀ {T : Transport E} {M : Surface → X → Readout Ω E},
      T.Coherent (EU F spatial) M → Nonempty Ω → Paired T (EU F spatial) F M h →
      ∀ q : Marks T (EU F spatial) F M h, q.Central → q.Exact →
      ∀ {J : ↥neutral →ₗᵢ[ℂ] E} {τ : X → (E →ₗᵢ[ℂ] E)}, Fixed J τ →
      let P := observed F T M (axis 0) (axis 1) r
      Orbit τ (P r) (J ξ) →
      ∀ x, compress J (P r x) ξ = evolved β ρ w h r x 0 1 ξ →
      (∃ α L : ℝ, 0 < α ∧ 0 < L ∧ ∀ᶠ t : ℝ in 𝓝[≠] r,
        ∀ y, compress J (P t y) ξ = evolved β ρ w h t y 0 1 ξ →
        Witness F T M (axis 0) (axis 1) r t (J ξ) y α L (C*h/(4*R*(1+R)))) ∧
      (Small T F r (cloud (P r) (J ξ)) →
        ∀ η : ℝ, 2*R*η < C*h → ∀ᶠ t : ℝ in 𝓝[≠] r, ∀ y,
          η*|t-r| < ‖compress J (P t y) ξ - evolved β ρ w h t y 0 1 ξ‖) := by
  obtain ⟨C,D,hC,hD,hu⟩ := vacuum_test w hb β ρ
  obtain ⟨k,R,hk,hR,hp'⟩ := patch E H hp ha (axis 0) (axis 1)
  refine ⟨C,D,k,R,hC,hD,hk,hR,?_⟩
  filter_upwards [hu] with h h0 r hr hd U hU
  obtain ⟨ξ,hξ,h1,hs⟩ := h0.2 r hd U hU
  refine ⟨ξ,hξ,h1,?_⟩
  intro T M hc ho rp q hj he J τ hJ P m x hx
  have hg := hp' hc ho h0.1.ne' rp q hj he
  rw [metric_at] at hx
  obtain ⟨⟨α,L,hα,hL,hfirst⟩,hsecond⟩ := consequence hg H hp hr hJ m hx (mul_pos hC h0.1) hs
  refine ⟨⟨α,L,hα,hL,?_⟩,?_⟩
  · filter_upwards [hfirst] with t ht y hy
    rw [metric_at] at hy
    exact ht y hy
  · intro hT η hη
    filter_upwards [hsecond hT η hη] with t ht y
    rw [metric_at]
    simpa only [h1,mul_one] using ht y

#print axioms vacuum
#print axioms Small.price
#print axioms Small.isolated
#print axioms StrongTime.small
#print axioms Orbit.strong
end ADM.Slice.Holonomy.State
