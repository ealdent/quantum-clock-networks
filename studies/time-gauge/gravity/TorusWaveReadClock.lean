import TorusWaveReadChannels

/-! # An internal two-channel clock with a signed calibrated frequency -/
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

structure Dial (A : Family) (κ s ν : ℝ) (p q : ℝ → ↥neutral) : Prop where
  nonzero : ν ≠ 0
  law : Signal A κ s ν p q
  input : ∀ h > 0, survival A κ s p q h 0 = 1
  output : Tendsto (fun h => survival A κ s p q h (halfPeriod ν)) (𝓝[>] 0) (𝓝 0)
  current : Tendsto (fun z : ℝ × ℝ => deriv (sine A κ s p q z.1) z.2) zoom (𝓝 (-ν/2))
  resolves : ∀ᶠ h in 𝓝[>] (0:ℝ), Separates
    (survival A κ s p q h) (sine A κ s p q h) ν

theorem Arms.dial (h : Arms α β R C p q)
    (ha : Stable A s) (hl : Center A s α L) (hk : Center A s β K)
    (hc : κ ≠ 0) (hne : K ≠ L) : Dial A κ s (κ*(K-L)) p q := by
  have hn := mul_ne_zero hc (sub_ne_zero.mpr hne)
  have hf := interference ha hl hk h.left h.right h.orth κ
  have hh := binary hf (fun _ ht => h.normalized ht norm_one) hn
  refine ⟨hn,h.signal ha hl hk κ,hh.1,hh.2,?_,
    separate ha hl hk h.left h.right h.orth hn⟩
  rw [show -(κ*(K-L))/2 = κ*(L-K)/2 by ring]
  exact Short.slope ha hl hk h.left h.right h.orth κ

theorem survival_limit (hf : Survival A κ s ν (plus p q)) {v : ℝ} (hv : 0 ≤ v) :
    Tendsto (fun h => survival A κ s p q h v) (𝓝[>] 0) (𝓝 (fringe ν v)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [hf v hv _ (half_pos he)] with h hh
  rw [Real.dist_eq]
  exact (hh v ⟨hv,le_rfl⟩).trans_lt (half_lt_self he)

#print axioms Arms.dial
#print axioms survival_limit

end ADM.Quantum.TorusAtlas.Clip.WaveRead
