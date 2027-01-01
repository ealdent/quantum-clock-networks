import SliceLoopStateOrbit

/-! # A fixed unit test in any specified dense domain -/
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

theorem pick {D : Submodule ℂ W} (hd : Dense (D : Set W))
    (ha : ∀ t, IsSelfAdjoint (G t)) (hc : 0 ≤ c) (hf : LocalForm.Fast G c r) :
    ∃ ξ ∈ D, ‖ξ‖ = 1 ∧ LocalForm.sensitive G (c*‖ξ‖^2) ξ r := by
  obtain ⟨V,hg,hv,h⟩ := hf
  obtain ⟨ξ,hξ,hs⟩ := LocalForm.sensitive_exists hd ha hg hv hc h
  let α := ((‖ξ‖)⁻¹:ℝ)
  have hx := norm_pos_iff.mpr hs.ne_zero
  have hp : 0 < α := inv_pos.mpr hx
  have hn : ‖(α:ℂ)‖ = α := by rw [Complex.norm_real,Real.norm_of_nonneg hp.le]
  refine ⟨(α:ℂ) • ξ,D.smul_mem _ hξ,?_,?_⟩
  · rw [norm_smul,hn]
    exact inv_mul_cancel₀ hx.ne'
  · filter_upwards [hs] with t ht
    simp only [map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
      ← mul_sub,norm_mul,norm_smul,hn]
    refine lt_of_eq_of_lt ?_ (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left ht hp) hp)
    ring

open Quantum
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open Motion (WaveBounds)
open AntiWick.Infinite (neutral)
open NeutralPoint (evolved)
open TorusSpace (axis)
variable {s c₀ a : ℝ} {u : Atlas s c₀}

theorem metric_at (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (h t : ℝ) (y : X) :
    evolved β ρ w h t y 0 1 = LocalForm.metric β ρ w h t := by
  have h' := (Reduction.vacuum_moves β ρ w h t 0 1).reduced Reduction.neutral_fixed y 0
  simpa only [NeutralPoint.evolvedFull_compress] using h'

/-- The choice precedes every lift, including its Hilbert space. The state
may depend on h and on the reference time r, never on the second time. -/
theorem vacuum_test (w : Window u a) (hb : WaveBounds u a) (β : ScaleTT.Frame)
    (ρ : TorusQuantum.Width) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h ∧
    ∀ r : ℝ, |r| < D → ∀ U : Submodule ℂ ↥neutral, Dense (U : Set ↥neutral) →
      ∃ ξ ∈ U, ‖ξ‖ = 1 ∧ LocalForm.sensitive (LocalForm.metric β ρ w h) (C*h*‖ξ‖^2) ξ r := by
  obtain ⟨C,D,hC,hD,h⟩ := LocalForm.motion_fast w hb β ρ
  refine ⟨C,D,hC,hD,?_⟩
  filter_upwards [h,self_mem_nhdsWithin] with h hf hpos
  have hh : 0 < h := hpos
  exact ⟨hh,fun r hr _ hd => pick hd (LocalForm.metric_self _ _ _ _) (by positivity) (hf r hr)⟩

#print axioms pick
#print axioms metric_at
#print axioms vacuum_test
end ADM.Slice.Holonomy.State
