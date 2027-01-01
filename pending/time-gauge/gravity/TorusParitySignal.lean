import TorusParityBound

/-! # The whole limiting probability curve from a single parity counter -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.WaveParity
open Filter Set
open LatticeCharge (Site idx)
open TorusUnitary (Path)
open AntiWick.Infinite (AllMode AllOcc neutral physical component vacuum vacuum_unit)
open AntiWick (Invariant)
open AntiWick.Infinite.Packet (Localized scaled observable)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open InsideWave Short WaveRead AntiWick.Infinite.Packet
variable {s c a d : ℝ} {u : Atlas s c} {i j k : Site} {b : ScaleTT.Frame} {ρ : TorusQuantum.Width}

variable {A : Family} {p : ℝ → ↥neutral} {C : ℝ}

def Curve (k : Site) (A : Family) (κ s ν : ℝ) (p : ℝ → ↥neutral) :=
  ∀ D ≥ 0, ∀ ε > 0, ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ v ∈ Icc 0 D,
    |reading k A κ s h (p h) v - ideal ν v| ≤ ε

theorem signal (t : Test u a i j k d) (hp : Input b ρ i j k d C p)
    (ha : Correct u b ρ i j k d A) :
    Curve k A (-4/c) s (WaveRead.tone u i j k d) p := by
  intro D hD ε he
  have he' : 0 < ε/3 := by positivity
  have hq := reflected t.triad hp
  have h0 := almost_orthogonal (ha.2 low) (ha.2 high) hp.localizes hq (distinct_energies t)
  filter_upwards [h0.eventually (ge_mem_nhds he'),self_mem_nhdsWithin,
    local_phase ha.1 (ha.2 low) hp.localizes (-4/c) D hD (ε/3) he',
    local_phase ha.1 (ha.2 high) hq (-4/c) D hD (ε/3) he'] with h hh hpos hl hr v hv
  have hu : ∀ x, ‖propagator A (-4/c) s h v x‖ = ‖x‖ := (A h).U_norm _ _ _
  exact (error hu (hp.localizes.unit h hpos) hh (hl v hv) (hr v hv)).trans (by linarith)

#print axioms signal

end ADM.Quantum.TorusAtlas.Clip.WaveParity
