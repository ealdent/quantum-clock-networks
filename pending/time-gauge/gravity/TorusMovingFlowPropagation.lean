import TorusMovingFlowPath
import TorusMotionFlowPropagation
import TorusChargeEscape

/-! # Quantum propagation along the full moving orbit -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter Set
open scoped Topology ContDiff
open LatticeCharge (Site idx)
open TorusAtlas (Atlas Ball Coord weaken shearUnit wave)
open TorusAtlas.Clip (Window Slots slots domain domain_iff compact compactSet mem_compactSet)
open Osgood
open Real (exp sqrt)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c a T ε D B L C t E K : ℝ} {u : Atlas s c} {w : Window u a}
  {d d₀ z v : Input} {γ : ℝ → Input}

open AntiWick.Infinite
open AntiWick.Infinite.Packet (Labels Localized Initialized)
variable {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {ψ : ℝ → ↥neutral}


namespace Segment
variable (q : Segment u a T ε γ)
include q

/-- One minimum over translations works simultaneously for all preparations
localized on the same initial orbit. -/
theorem propagation (w : Window u a) (hk : 1 ≤ K)
    (hC : ∀ d ∈ domain s a, ∀ z ∈ domain s a, d.1 = z.1 → Control u d z K)
    (h9 : ∃ D > 0, ∃ C ≥ 0, BoundNine T D C w (detector u T ε γ))
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) :
    ∃ F, OrbitMinimum T (costAt β ρ w (detector u T ε γ)) F ∧
      ∀ ψ : ℝ → ↥neutral, Localized (label β ρ γ 0) ψ →
        Propagates T β ρ w F (label β ρ γ) ψ := by
  obtain ⟨D,hD,C,hC₀,h₉⟩ := h9
  obtain ⟨F,hF,hB,v⟩ := (q.path w hk hC).barrier (q.regular w) hD hC₀ h₉ β ρ
  exact ⟨F,hF,fun _ hp => hB.propagates (v.barrier_track hB) hp⟩

/-- Uniform weak concentration on the translation orbit, with the same
physical preparation for all bounded continuous tests. -/
theorem husimi (w : Window u a) (hk : 1 ≤ K)
    (hC : ∀ d ∈ domain s a, ∀ z ∈ domain s a, d.1 = z.1 → Control u d z K)
    (h9 : ∃ D > 0, ∃ C ≥ 0, BoundNine T D C w (detector u T ε γ))
    (hp : Localized (label β ρ γ 0) ψ) {f : Labels → ℝ} {M : ℝ}
    (hf : Continuous f) (hb : ∀ z, |f z| ≤ M) :
    UniformZero (𝓝[>] 0) T (fun h t =>
      Packet.husimi (packetState β ρ w ψ h t) h f - Packet.orbit f (label β ρ γ t)) := by
  obtain ⟨_,_,hh⟩ := q.propagation w hk hC h9 β ρ
  exact (hh ψ hp).2.2.2.2 f hf M hb

/-- A vacuum starting point permits direct initialization by projected
coherent states on finite sets of sites. -/
theorem prepared (w : Window u a) (hk : 1 ≤ K)
    (hC : ∀ d ∈ domain s a, ∀ z ∈ domain s a, d.1 = z.1 → Control u d z K)
    (h9 : ∃ D > 0, ∃ C ≥ 0, BoundNine T D C w (detector u T ε γ))
    (hv : LatticeExact.Vacuum c (u.z (γ 0)) (u.W (γ 0)))
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) :
    ∃ ψ : ℝ → ↥neutral, Initialized (label β ρ γ 0) ψ ∧
      ∃ F, OrbitMinimum T (costAt β ρ w (detector u T ε γ)) F ∧
        Propagates T β ρ w F (label β ρ γ) ψ := by
  obtain ⟨ψ,hi⟩ := Packet.Chart.prepare β ρ u (q.solution 0 (q.in_time q.zero)).1 hv
  obtain ⟨F,hF,hh⟩ := q.propagation w hk hC h9 β ρ
  exact ⟨ψ,hi,F,hF,hh ψ hi.localized⟩

/-- Product-topology localization also admits an exactly neutral family for
arbitrary labels. Nonzero classical charge can escape to high modes. This makes
no assertion of vacuum constraints on the limiting data. -/
theorem particles (w : Window u a) (hk : 1 ≤ K)
    (hC : ∀ d ∈ domain s a, ∀ z ∈ domain s a, d.1 = z.1 → Control u d z K)
    (h9 : ∃ D > 0, ∃ C ≥ 0, BoundNine T D C w (detector u T ε γ))
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) :
    ∃ ψ : ℝ → ↥neutral, Localized (label β ρ γ 0) ψ ∧
      (∀ h, ψ h ∈ TorusAtlas.Clip.Boundary.particles) ∧
      ∃ F, OrbitMinimum T (costAt β ρ w (detector u T ε γ)) F ∧
        Propagates T β ρ w F (label β ρ γ) ψ := by
  obtain ⟨ψ,hi,hf,_⟩ := Packet.exists_escape_packet (label β ρ γ 0)
  obtain ⟨F,hF,hh⟩ := q.propagation w hk hC h9 β ρ
  exact ⟨ψ,hi,hf,F,hF,hh ψ hi⟩

#print axioms propagation
#print axioms husimi
#print axioms prepared
#print axioms particles

end Segment
end ADM.Quantum.Motion.Moving
