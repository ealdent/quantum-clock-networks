import TorusMotionFlowNine

/-! # Propagation in the full neutral Hilbert space about a moving vacuum geometry -/
noncomputable section
namespace ADM.Quantum.Motion
open Filter Set
open scoped Topology ContDiff
open LatticeCharge (Site idx)
open TorusAtlas (Atlas Coord weaken shearUnit wave)
open TorusAtlas.Clip (Window Slots slots domain domain_iff compact compactSet mem_compactSet)
open TorusAtlas.Homogeneous (Trajectory)
open Osgood
open Real (exp sqrt)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c a T ε D B L C t E : ℝ} {u : Atlas s c} {w : Window u a}
  {d d₀ z v : TorusAtlas.State} {γ : ℝ → TorusAtlas.State}

open AntiWick.Infinite
open AntiWick.Infinite.Packet (Labels Localized Initialized)
variable {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {ψ : ℝ → ↥neutral}


def label (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (γ : ℝ → TorusAtlas.State) (t : ℝ) : Labels :=
  Packet.Chart.canonical β ρ (γ t).2.1 (γ t).2.2

namespace Segment
variable (q : Segment u a T ε γ)
include q

theorem no_wave (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (ht : |t| ≤ T)
    (i : Site) (k : Bool) : label β ρ γ t (.inr (i,k)) = 0 := by
  rw [label,Packet.Chart.canonical_eq]
  cases k <;> apply Complex.ext <;>
    simp [TorusAtlas.Clip.encode,TorusAtlas.Clip.qr,TorusAtlas.Clip.pi,(q.pure ht).1,(q.pure ht).2]

theorem square (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (ht : |t| ≤ T) :
    Packet.SquareSummable (label β ρ γ t) := by
  classical
  refine summable_of_ne_finset_zero
    (s := (Finset.univ : Finset (Fin 5)).image (Sum.inl : Fin 5 → AllMode)) ?_
  rintro (g|⟨i,k⟩) hj
  · exact (hj (Finset.mem_image.mpr ⟨g,Finset.mem_univ _,rfl⟩)).elim
  simp [q.no_wave β ρ ht]

theorem fixed_label (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (ht : |t| ≤ T)
    (j : I) (r : ℝ) :
    AntiWick.turn (AntiWick.Infinite.component j) r (label β ρ γ t) = label β ρ γ t := by
  funext i
  rcases i with g|⟨i,k⟩
  · simp [AntiWick.turn,Bargmann.phase,AntiWick.Infinite.component]
  simp [AntiWick.turn,q.no_wave β ρ ht]

theorem orbit (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (ht : |t| ≤ T)
    (f : Labels → ℝ) : Packet.orbit f (label β ρ γ t) = f (label β ρ γ t) := by
  have circ (j : I) (g : Labels → ℝ) :
      Packet.circle j g (label β ρ γ t) = g (label β ρ γ t) := by
    simp only [Packet.circle,q.fixed_label β ρ ht,intervalIntegral.integral_const,sub_zero,
      smul_eq_mul]
    exact inv_mul_cancel_left₀ Real.two_pi_pos.ne' _
  rw [Packet.orbit,circ,circ,circ]

/-- One orbit-minimized detector family works for every preparation
localized at the same initial classical data. -/
theorem propagation (w : Window u a) (b : WaveBounds u a)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) :
    ∃ F, OrbitMinimum T (costAt β ρ w (energy u T ε γ)) F ∧
      ∀ ψ : ℝ → ↥neutral, Localized (label β ρ γ 0) ψ →
        Propagates T β ρ w F (label β ρ γ) ψ := by
  obtain ⟨D,hD,C,hC,h9⟩ := q.nine w b
  obtain ⟨F,hF,hB,v⟩ := (q.path w b).barrier (q.regular w) hD hC h9 β ρ
  exact ⟨F,hF,fun _ hp => hB.propagates (v.barrier_track hB) hp⟩

theorem prepared (w : Window u a) (b : WaveBounds u a)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) :
    ∃ ψ : ℝ → ↥neutral, Initialized (label β ρ γ 0) ψ ∧
      ∃ F, OrbitMinimum T (costAt β ρ w (energy u T ε γ)) F ∧
        Propagates T β ρ w F (label β ρ γ) ψ := by
  obtain ⟨ψ,hi⟩ := Packet.Chart.prepare β ρ u (q.solution.inside 0 q.solution.start)
    (q.solution.vacuum q.solution.start)
  obtain ⟨F,hF,hp⟩ := q.propagation w b β ρ
  exact ⟨ψ,hi,F,hF,hp _ hi.localized⟩

/-- The initial center has only five possible nonzero entries, so the
unmodified normalized coherent projection works at every positive h. -/
def packet (q : Segment u a T ε γ) (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) :=
  Packet.Fixed.packet (label β ρ γ 0) (q.square β ρ (by simpa using q.time))

theorem localized (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) :
    Localized (label β ρ γ 0) (q.packet β ρ) :=
  Packet.Chart.fixed β ρ u (q.solution.inside 0 q.solution.start)
    (q.solution.vacuum q.solution.start) (q.square β ρ (by simpa using q.time))

theorem coherent (w : Window u a) (b : WaveBounds u a)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) :
    ∃ F, OrbitMinimum T (costAt β ρ w (energy u T ε γ)) F ∧
      Propagates T β ρ w F (label β ρ γ) (q.packet β ρ) := by
  obtain ⟨F,hF,hp⟩ := q.propagation w b β ρ
  exact ⟨F,hF,hp _ (q.localized β ρ)⟩

/-- In the homogeneous case the full limit is a point for every bounded
continuous test, including tests that break translation invariance. -/
theorem husimi (w : Window u a) (b : WaveBounds u a)
    (hp : Localized (label β ρ γ 0) ψ) {f : Labels → ℝ} {M : ℝ}
    (hf : Continuous f) (hb : ∀ z, |f z| ≤ M) :
    UniformZero (𝓝[>] 0) T (fun h t =>
      Packet.husimi (packetState β ρ w ψ h t) h f - f (label β ρ γ t)) := by
  obtain ⟨_,_,v⟩ := q.propagation w b β ρ
  intro δ hδ
  filter_upwards [(v ψ hp).2.2.2.2 f hf M hb δ hδ] with h hh t ht
  simpa only [q.orbit β ρ ht] using hh t ht

#print axioms propagation
#print axioms prepared
#print axioms coherent
#print axioms husimi
end Segment

end ADM.Quantum.Motion
