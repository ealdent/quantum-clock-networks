import SliceBranchTensorSymbol
import SliceMultiVacuumMetric

/-! # A spatial metric ratio on both actual Einstein histories -/

noncomputable section
namespace ADM.Slice.Branch.Tensor
open Filter Set
open scoped Topology
open Quantum Quantum.Motion
open Quantum.AntiWick.Infinite (neutral)
open Quantum.AntiWick.Infinite.Packet (Localized)
open Quantum.TorusAtlas (Atlas)
open Quantum.TorusAtlas.Clip (Window)
open Quantum.Osgood (UniformZero packetState clockU atPlanck)
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 1450000

variable {s c a p₁ p₂ T₁ T₂ ε₁ ε₂ D : ℝ} {j : Fin 5} {u : Atlas s c}
  {γ₁ γ₂ : ℝ → TorusAtlas.State}
  {q₁ : Launch u a j p₁ T₁ ε₁ γ₁} {q₂ : Launch u a j p₂ T₂ ε₂ γ₂}
  (hs : Split q₁ q₂ D) (hd : 0 ≤ D)
  (w : Window u a) (hb : WaveBounds u a) (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
  (ψ χ : ℝ → ↥neutral) (hψ : Localized (label β ρ γ₁ 0) ψ)
  (hχ : Localized (label β ρ γ₂ 0) χ)
open Quantum.TorusAtlas (Gauge)

/-- Normalized shear of the marked spatial metric. Here a and j are the
fixed calibration, and G is evaluated at a spacetime event. -/
def ratio (a : ℝ) (j : Fin 5) (G : V →L[ℝ] V →L[ℝ] ℝ) : ℝ :=
  Multi.spatialProbe (Signal.weight a j) G / Multi.spatialProbe Signal.third G

theorem ratio_eq {p T ε t : ℝ} {γ : ℝ → TorusAtlas.State}
    (q : Launch u a j p T ε γ) (b : Gauge u) (x : X) (ht : |t| ≤ T) :
    ratio a j ((Einstein.segmentFrame b (Signal.segment q)).g (t,x)) =
      Readout.pointer u a γ j t := by
  rw [ratio,Multi.probe_shear q b x ht,Multi.probe_scale q b x ht,
    mul_div_cancel_left₀ _ (Real.exp_pos _).ne']

/-- For launches separated in speed the two metric readings are distinct
at every nonzero common time. The same bound holds for independent gauges. -/
theorem ratio_gap (hq : Distinct.Separated q₁ q₂)
    (b₁ b₂ : Gauge u) (x y : X) {t : ℝ} (ht : |t| ≤ min T₁ T₂) :
    Readout.speed u a j p₁ * (|t| / 2) ≤
    |ratio a j ((Multi.vacuum q₁ q₂ b₁ false).g (t,x)) -
     ratio a j ((Multi.vacuum q₁ q₂ b₂ true).g (t,y))| := by
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp ht
  rw [Multi.vacuum,Multi.vacuum,ratio_eq q₁ b₁ x h₁,ratio_eq q₂ b₂ y h₂,
    show |t| / 2 = |t| - |t| / 2 by ring]
  exact Distinct.candidate_gap hq (Signal.radius_pos q₁) h₁ h₂

include hs hd hb hψ hχ

/-- One time-independent Hermitian contraction on the neutral Hilbert
space compares with one initial diagonal geometry. The threshold is
independent of time, amplitudes, gauges and spatial events. -/
theorem metric (hm : D ≤ min T₁ T₂) :
    ∀ δ > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z v : ℂ, ∀ t : ℝ, |t| ≤ D →
      ∀ b₁ b₂ : Gauge u, ∀ x y : X,
      ‖Readout.meter a ρ j h (packetState β ρ w (prepare ψ χ z v) h t) -
        clockU (atPlanck β h) ρ w t
          (diagonal (Sharp.projection a ρ j p₁ p₂ h)
            (ratio a j ((Multi.vacuum q₁ q₂ b₁ false).g (t,x)))
            (ratio a j ((Multi.vacuum q₁ q₂ b₂ true).g (t,y)))
            (prepare ψ χ z v h))‖ < δ := by
  intro δ hδ
  filter_upwards [shear hs hd w hb β ρ ψ χ hψ hχ hm j δ hδ] with h hh z v t ht b₁ b₂ x y
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp (ht.trans hm)
  rw [Multi.vacuum,Multi.vacuum,ratio_eq q₁ b₁ x h₁,ratio_eq q₂ b₂ y h₂]
  exact hh z v t ht

#print axioms ratio_gap
#print axioms metric
end ADM.Slice.Branch.Tensor
