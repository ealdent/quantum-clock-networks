import SliceBranchInstrument
import SliceBranchSharp
import SliceDistinct
import TorusMotionClock

/-! # Nonempty two-launch families with a single joint detector -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Branch
open Quantum Quantum.Osgood.Pair
open Quantum.AntiWick.Infinite (End neutral)
open Quantum.Motion
open Quantum.AntiWick.Infinite.Packet (Localized)
open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.TorusAtlas.Clip (Window)
open Quantum.Osgood (UniformZero packetState)
variable {s c a p₁ p₂ T₁ T₂ ε₁ ε₂ η δ D t : ℝ} {j : Fin 5} {u : Atlas s c}
  {γ₁ γ₂ : ℝ → TorusAtlas.State}
  (q₁ : Launch u a j p₁ T₁ ε₁ γ₁) (q₂ : Launch u a j p₂ T₂ ε₂ γ₂)
/-- The common interval also supports the ideal sign projection of the meter. -/
def Split (_q₁ : Launch u a j p₁ T₁ ε₁ γ₁) (_q₂ : Launch u a j p₂ T₂ ε₂ γ₂) (D : ℝ) : Prop :=
  ∀ (w : Window u a), WaveBounds u a → ∀ (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (ψ χ : ℝ → ↥neutral), Localized (label β ρ γ₁ 0) ψ →
      Localized (label β ρ γ₂ 0) χ →
      UniformZero (𝓝[>] 0) D (fun h t => ‖Sharp.projection a ρ j p₁ p₂ h
        (packetState β ρ w ψ h t) - packetState β ρ w ψ h t‖) ∧
      UniformZero (𝓝[>] 0) D (fun h t => ‖Sharp.projection a ρ j p₁ p₂ h
        (packetState β ρ w χ h t)‖)

theorem common (hp : p₁ ≠ p₂) :
    ∃ D : ℝ, 0 < D ∧ D ≤ min T₁ T₂ ∧ Reads q₁ q₂ D ∧
      Split q₁ q₂ D := by
  obtain ⟨D,hd,hm,hx,hy⟩ := strong q₁ q₂ hp
  refine ⟨D,hd,hm,?_,?_⟩
  · intro w hb β ρ ψ χ hψ hχ n hn
    apply joint_of_signal q₁ q₂ w hm ρ hn _ _ (hx w hb β ρ ψ hψ) (hy w hb β ρ χ hχ)
    · intro h hh t _
      rw [packetState,LinearIsometryEquiv.norm_map,hψ.unit _ hh]
    · intro h hh t _
      rw [packetState,LinearIsometryEquiv.norm_map,hχ.unit _ hh]
  · intro w hb β ρ ψ χ hψ hχ
    exact ⟨Sharp.accept_on q₁ w (le_min_iff.mp hm).1 (hx w hb β ρ ψ hψ),
      Sharp.reject_on q₂ w (le_min_iff.mp hm).2 (hy w hb β ρ χ hχ)⟩
/-- Existence on either cosmological orientation, with arbitrarily
small nonzero kicks, the actual coherent preparations and a finite POVM. -/
theorem examples (s : ℝ) {c : ℝ} (hc : c ≠ 0) :
    ∃ (u : Atlas s c) (a : ℝ) (w : Window u a), WaveBounds u a ∧ Nonempty (Gauge u) ∧
      ∀ j : Fin 5, ∀ d : ℝ, 0 < d →
      ∃ p₁ T₁ ε₁ γ₁ p₂ T₂ ε₂ γ₂, ∃ q₁ : Launch u a j p₁ T₁ ε₁ γ₁,
      ∃ q₂ : Launch u a j p₂ T₂ ε₂ γ₂, ∃ D : ℝ,
        |p₁| < d ∧ |p₂| < |p₁| ∧ Distinct.Separated q₁ q₂ ∧
        0 < D ∧ D ≤ min T₁ T₂ ∧ Reads q₁ q₂ D ∧ Split q₁ q₂ D ∧
        ∀ (β : ScaleTT.Frame) (ρ : TorusQuantum.Width),
          (∀ h, Sample.IsPOVM (Sample.measurement (meter a ρ j p₁ p₂ h) (Sample.resolution h))) ∧
          Joint q₁ q₂ D ρ Sample.resolution
            (packetState β ρ w (q₁.segment.packet β ρ))
            (packetState β ρ w (q₂.segment.packet β ρ)) := by
  obtain ⟨u⟩ := Quantum.TorusAtlas.atlas_exists s hc
  obtain ⟨a,w,hb⟩ := valid_window u
  refine ⟨u,a,w,hb,Quantum.TorusAtlas.gauge_exists u,?_⟩
  intro j d hd
  obtain ⟨p₁,T₁,ε₁,γ₁,p₂,T₂,ε₂,γ₂,q₁,q₂,h₁,h₂,h⟩ := Distinct.launches w j hd
  obtain ⟨D,hD,hm,hr,hp⟩ := common q₁ q₂ (Distinct.kicks_ne h)
  refine ⟨p₁,T₁,ε₁,γ₁,p₂,T₂,ε₂,γ₂,q₁,q₂,D,h₁,h₂,h,hD,hm,hr,hp,?_⟩
  intro β ρ
  exact ⟨fun h => Sample.povm (hermitian _ _ _ _ _ h) (contraction _ _ _ _ _ h) _,
    hr w hb β ρ _ _ (q₁.segment.localized β ρ) (q₂.segment.localized β ρ)
      _ Sample.resolution_limit⟩

#print axioms common
#print axioms examples

end Branch

end ADM.Slice
