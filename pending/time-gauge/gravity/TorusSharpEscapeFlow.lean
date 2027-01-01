import TorusSharpSpread
import TorusSharpEscape

/-! # All ten shear errors escape uniformly under the interacting clock -/
noncomputable section
namespace ADM.Quantum.Sharp.Free
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open AntiWick (Fock)
open AntiWick.Infinite (neutral physical_selfAdjoint)
open Osgood (Detector)
open NormalField (Op)
variable {a b k h : ℝ} {i : Fin 5}
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window Labels)
open Osgood (axis TimeContinuous measureOp clockK clock_regular atPlanck packetState)
open Motion (Input label)
open Motion.Moving (Segment)
open TorusUnitary (Path)
variable {c s T ε t : ℝ} {u : Atlas s c}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a}
  {x y : ↥neutral}

open AntiWick.Infinite.Packet (Localized Initialized)
open AntiWick.Infinite.Packet.Cost (Within)
open Motion.Moving (Corresponds)
open Osgood (Propagates)
variable {ψ : ℝ → ↥neutral} {α : Labels} {γ : ℝ → Input}

theorem escape_flow_at (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (hp : Localized α ψ) (T : ℝ) (R δ : ℝ → ℝ)
    (hd : ∀ h > 0, 0 < δ h) (hd' : Tendsto δ (𝓝[>] 0) (𝓝 0)) :
    ∃ z : ℝ → D, Localized α (fun h => j (z h)) ∧
      (∀ h > 0, WaveLe (j (z h)) (ψ h) ∧ ∀ t : ℝ,
        ‖packetState β ρ w (fun h => j (z h)) h t - packetState β ρ w ψ h t‖ ≤ δ h) ∧
      Unresolved T ρ R (packetState β ρ w (fun h => j (z h))) := by
  obtain ⟨C,hC,hc⟩ := rate_bound ρ w
  obtain ⟨z,hz,he⟩ := escape_controlled hp ρ (fun h => R h + T*C) δ hd hd'
  refine ⟨z,hz,fun h hh => ⟨(he h hh).2.1,fun t => ?_⟩,?_⟩
  · rw [← U_eq_packet β ρ w hh,← U_eq_packet β ρ w hh,← map_sub,Path.U_norm]
    exact (he h hh).1
  intro h hh t ht i
  rw [← U_eq_packet β ρ w hh]
  constructor
  · refine (evolves_Q β ρ w hh i).large hC (fun r => (hc β i h r).1)
      (hz.unit h hh) ht ?_
    exact ⟨(positionScale ρ h:ℂ) • j (Q i (z h)),
      (scaled_iff (scale_pos ρ hh).ne').mpr ⟨_,graph_mem _ (z h),rfl⟩,
      fun c => ((he h hh).2.2 i c 0).1⟩
  · refine (evolves_P β ρ w hh i).large hC (fun r => (hc β i h r).2)
      (hz.unit h hh) ht ?_
    exact ⟨(positionScale ρ h:ℂ)⁻¹ • j (P h i (z h)),
      (scaled_iff (inv_ne_zero (scale_pos ρ hh).ne')).mpr
        ⟨_,graph_mem _ (z h),by rw [Complex.ofReal_inv]⟩,
      fun c => ((he h hh).2.2 i 0 c).2⟩

theorem escape_flow (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (hp : Localized α ψ) (T : ℝ) (R : ℝ → ℝ) :
    ∃ z : ℝ → D, Localized α (fun h => j (z h)) ∧
      (∀ h > 0, WaveLe (j (z h)) (ψ h) ∧ ∀ t : ℝ,
        ‖packetState β ρ w (fun h => j (z h)) h t - packetState β ρ w ψ h t‖ ≤ h) ∧
      Unresolved T ρ R (packetState β ρ w (fun h => j (z h))) :=
  escape_flow_at β ρ w hp T R id (fun _ hh => hh) nhdsWithin_le_nhds
#print axioms escape_flow_at
#print axioms escape_flow

end ADM.Quantum.Sharp.Free
