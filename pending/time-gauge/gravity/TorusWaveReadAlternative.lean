import TorusWaveReadLaw

/-! # A single binary outcome separates the Einstein gap from pairwise launch energies -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.WaveRead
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

open InsideWave Short AntiWick.Infinite.Packet
variable {s c a d : ℝ} {u : Atlas s c} {i j k : Site} {b : ScaleTT.Frame} {ρ : TorusQuantum.Width}

open TorusRead (balanced balanced_unit probability probability_stable)
variable {α β : Labels} {p q : ℝ → ↥neutral} {R : Finset AllMode} {C : ℝ}
  {A : Family} {L K κ ν ε : ℝ}

/-- Only the local packet energies enter. No global boundedness uniform in h
is required beyond the two centers and launch stability. -/
structure Alternative (b : ScaleTT.Frame) (ρ : TorusQuantum.Width) (s : ℝ)
    (i j k : Site) (d : ℝ) (A : Family) : Prop where
  stable : Stable A s
  corners : ∃ f : Corner → ℝ, SymmetricCorners f ∧ Pairwise f ∧
    Center A s (cornerLabel b ρ i j k d low) (f low) ∧
    Center A s (cornerLabel b ρ i j k d high) (f high)

theorem comparison (h : Probe b ρ i j k d C p q)
    (ha : Alternative b ρ s i j k d A) (κ : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    Tendsto (fun t => survival A κ s p q t v) (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨f,hs,hw,hl,hk⟩ := ha.corners
  have hm := interference ha.stable hl hk h.left h.right h.orth κ
  simpa [pairwise_equal hs hw,fringe] using survival_limit hm hv

theorem distinguish (t : Test u a i j k d) (h : Probe b ρ i j k d C p q)
    (ha : Correct u b ρ i j k d A)
    {B : Family} (hb : Alternative b ρ s i j k d B) (κ : ℝ) (he : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0:ℝ),
      let v := halfPeriod (tone u i j k d)
      survival A (-4/c) s p q r v < ε ∧
      1-ε < survival B κ s p q r v := by
  have hc := calibrated t h ha
  exact (hc.output.eventually (gt_mem_nhds he)).and
    ((comparison h hb κ (duration_pos hc.nonzero).le).eventually
      (lt_mem_nhds (by linarith)))

#print axioms comparison
#print axioms distinguish

end ADM.Quantum.TorusAtlas.Clip.WaveRead
