import SliceHolonomyCostPhase

/-! # Forced loop action for the nonlinear reduced vacuum evolution -/
noncomputable section
namespace ADM.Slice.Holonomy
open Pair Filter Set
open ContinuousMeter (Readout SmoothFamily)
open LocalAction.Torus (EU Periodic spatial chord chord_nonneg)
open Events (component component_local)
open Reduction (Fixed Moves Response)
open scoped Topology ContDiff InnerProductSpace Real
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4200
set_option maxHeartbeats 1800000

variable {E W Ω : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  [TopologicalSpace Ω] [CompactSpace Ω]
  {F : Ω → Frame} {M : Surface → X → Readout Ω E} {T : Transport E}
  {O B : Surface} {h b k R r t c D σ : ℝ} {x y z v w : X}
  {G : ℝ → X → Op W} {J : W →ₗᵢ[ℂ] E} {τ : X → (E →ₗᵢ[ℂ] E)}

open Quantum
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open Motion (WaveBounds)
open AntiWick.Infinite (neutral)
open NeutralPoint (evolved)
open TorusSpace (axis)
variable {s c₀ a : ℝ} {u : Atlas s c₀}

/-- Uniform geometric constants are chosen before the instrument or Planck
scale. Only the anchored measurement at the first time has to be covariant.
Each of the two calibrations compares just one event with the physical
spatial 01 entry. -/
theorem vacuum (w : Window u a) (hb : WaveBounds u a) (β : ScaleTT.Frame)
    (ρ : TorusQuantum.Width) (H : SmoothFamily F) (hp : Periodic F spatial)
    (ha : horizontal b ∈ EU F spatial)
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] :
    ∃ C D k R : ℝ, 0 < C ∧ 0 < D ∧ 0 < k ∧ 0 < R ∧
    ∀ᶠ h : ℝ in 𝓝[>] 0,
    ∀ {T : Transport E} {M : Surface → X → Readout Ω E} {O : Surface},
      T.Coherent (EU F spatial) M → Nonempty Ω → Paired T (EU F spatial) F M h →
      ∀ q : Marks T (EU F spatial) F M h, q.Central → q.Exact →
      ∀ {J : ↥neutral →ₗᵢ[ℂ] E} {τ : X → (E →ₗᵢ[ℂ] E)}, Fixed J τ →
      let P := meter F T M O (axis 0) (axis 1)
      ∀ r, |r-b| < k → |r| < D → Moves J τ (P r) →
      ∀ x, compress J (P r x) = evolved β ρ w h r x 0 1 →
      (∃ α L : ℝ, 0 < α ∧ 0 < L ∧
        ∀ᶠ t : ℝ in 𝓝[≠] r, ∀ y, compress J (P t y) = evolved β ρ w h t y 0 1 →
        ∃ z B, α * scale r t < chord z y ∧ |t-r| ≤ L * scale r t^2 ∧
          Joint F r t z y B (L * scale r t^2) ∧
          Charged F T M O (axis 0) (axis 1) k r t z y (C*h/(4*R) * |t-r|)) ∧
      (T.TimeRegular F r → ∀ᶠ t : ℝ in 𝓝[≠] r, ∀ y,
        compress J (P t y) = evolved β ρ w h t y 0 1 →
        C*h/(4*R) * |t-r| ≤ trianglePrice F T M O (axis 0) (axis 1) r t y) := by
  obtain ⟨C,D,hC,hD,hr⟩ := Reduction.response w hb β ρ
  obtain ⟨k,R,hk,hR,hp'⟩ := patch E H hp ha (axis 0) (axis 1)
  refine ⟨C,D,k,R,hC,hD,hk,hR,?_⟩
  filter_upwards [hr,self_mem_nhdsWithin] with h hg hpos T M O hc ho rp q hj he J τ hJ
  have hh : 0 < h := hpos
  have hp₁ := hp' hc ho hh.ne' rp q hj he
  have hs : C*h/(4*R) < C*h/(2*R) :=
    div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith)
  intro P r h₁ h₂ m x hx
  exact ⟨hp₁.shrinking H hp hg h₁ h₂ hJ m hx (by positivity) hs,
    fun ht => hp₁.triangle H hp hg h₁ h₂ hJ m hx ht (by positivity) hs⟩

/-- If the reference is the launch anchor, time-regular transport rules
out exact nearby calibration even with no global composition law. -/
theorem vacuum_isolated (w : Window u a) (hb : WaveBounds u a) (β : ScaleTT.Frame)
    (ρ : TorusQuantum.Width) :
    ∃ D > (0:ℝ), ∀ᶠ h : ℝ in 𝓝[>] 0,
    ∀ {E Ω : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
      [TopologicalSpace Ω] [CompactSpace Ω] {F : Ω → Frame}
      {T : Transport E} {M : Surface → X → Readout Ω E} {r : ℝ},
      SmoothFamily F → Periodic F spatial → horizontal r ∈ EU F spatial → |r| < D →
      T.Coherent (EU F spatial) M → Nonempty Ω → Paired T (EU F spatial) F M h →
      ∀ q : Marks T (EU F spatial) F M h, q.Central → q.Exact →
      T.TimeRegular F r →
      ∀ {J : ↥neutral →ₗᵢ[ℂ] E} {τ : X → (E →ₗᵢ[ℂ] E)}, Fixed J τ →
      let P := meter F T M (horizontal r) (axis 0) (axis 1)
      Moves J τ (P r) → ∀ x, compress J (P r x) = evolved β ρ w h r x 0 1 →
        ∀ᶠ t : ℝ in 𝓝[≠] r, ∀ y, compress J (P t y) ≠ evolved β ρ w h t y 0 1 := by
  obtain ⟨_,D,_,hD,hr⟩ := Reduction.response w hb β ρ
  refine ⟨D,hD,?_⟩
  filter_upwards [hr,self_mem_nhdsWithin] with h hg hpos E Ω _ _ _ _ _ F T M r H hp ha hd
    hc ho rp q hj he ht J τ hJ P m x hx
  obtain ⟨k,R,hk,_,hu⟩ := patch E H hp ha (axis 0) (axis 1)
  have hP := hu hc ho (show 0 < h from hpos).ne' rp q hj he
  exact hP.isolated H hp hg (by simpa using hk) hd hJ m hx ht

#print axioms vacuum
#print axioms vacuum_isolated
#print axioms Patch.phase_obstruction
#print axioms Patch.isolated_of_quadratic
#print axioms Patch.outside
#print axioms Patch.shrinking
#print axioms Patch.isolated
#print axioms Patch.separation
#print axioms Patch.capacity
end ADM.Slice.Holonomy
