import SliceBranchSymbolScale
import SliceBranchSymbolClock

/-! # Launch-independent readings and bounded physical operators -/
noncomputable section
namespace ADM.Slice.Branch.Geometry
open Set Filter Quantum
open Quantum.AntiWick.Infinite (AllMode)
open Quantum.AntiWick.Infinite.Packet (Labels)
open Quantum.Motion (Launch label)
open Quantum.TorusAtlas (Atlas Gauge Ball)
open Quantum.TorusAtlas.Clip (Window compact compactSet mem_compactSet compact_subset domain_iff)
open Quantum.Osgood (Detector shearX shearP shearX_canonical shearP_canonical)
open TorusSpace (eval)
open Fiber (clipped clipped_mem clipped_eq clipped_continuous)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1300000

variable {s c a p p₁ p₂ T ε T₁ ε₁ T₂ ε₂ t : ℝ} {j : Fin 5} {u : Atlas s c}
  {γ γ₁ γ₂ : ℝ → TorusAtlas.State}


namespace Reading
open AntiWick.Infinite (physical_selfAdjoint physical_norm)

variable (F : Reading u) (w : Window u a) (ρ : TorusQuantum.Width) (τ : Stamp) (h : ℝ)

/-- Anti-Wick quantization at the same width as the continuum packet theorem. -/
def quant : AntiWick.Infinite.End := ((F.detector w ρ τ).dilate (Real.sqrt h)).act

theorem quant_sa : IsSelfAdjoint (F.quant w ρ τ h) :=
  physical_selfAdjoint _ _ _ ((F.detector w ρ τ).dilate (Real.sqrt h)).invariant

/-- The single bound uses the compact atlas image, independently of the
packet, scale indication, mode widths and semiclassical parameter. -/
theorem quant_norm : ‖F.quant w ρ τ h‖ ≤ (F.detector w ρ (fixed 0)).cap :=
  physical_norm _ _ ((F.detector w ρ τ).dilate (Real.sqrt h)).bounded
    ((F.detector w ρ τ).dilate (Real.sqrt h)).invariant

end Reading

variable (q₁ : Launch u a j p₁ T₁ ε₁ γ₁) (q₂ : Launch u a j p₂ T₂ ε₂ γ₂)

/-- Exact simultaneous realization for any time with the calibrated plateaus. -/
theorem calibrated_at (w : Window u a) (b : Gauge u) (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (ht : |t| ≤ min T₁ T₂)
    (hf : flag p₁ p₂ ((γ₁ t).2.2.1 j) = 1 ∧ flag p₁ p₂ ((γ₂ t).2.2.1 j) = -1) :
    Represents w ρ (common q₁ q₂ ρ) (label β ρ γ₁ t) (Multi.vacuum q₁ q₂ b false) b γ₁ t ∧
    Represents w ρ (common q₁ q₂ ρ) (label β ρ γ₂ t) (Multi.vacuum q₁ q₂ b true) b γ₂ t := by
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp ht
  exact ⟨represents q₁ w b β ρ _ h₁ (common_first q₁ q₂ β ρ h₁ hf.1),
    represents q₂ w b β ρ _ h₂ (common_second q₁ q₂ β ρ h₂ hf.2)⟩

/-- A common positive interval, one collection of time-independent detectors,
two different vacuum histories. Neither t nor a branch label is supplied to
the detector. The two launch calibrations are fixed before use. -/
theorem common_both (hp : p₁ ≠ p₂) :
    ∃ D : ℝ, 0 < D ∧ D ≤ min T₁ T₂ ∧
      ∀ (w : Window u a) (b : Gauge u) (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
        (t : ℝ), |t| ≤ D →
      Represents w ρ (common q₁ q₂ ρ) (label β ρ γ₁ t) (Multi.vacuum q₁ q₂ b false) b γ₁ t ∧
      Represents w ρ (common q₁ q₂ ρ) (label β ρ γ₂ t) (Multi.vacuum q₁ q₂ b true) b γ₂ t := by
  obtain ⟨D,hpos,hD,hf⟩ := plateaus q₁ q₂ hp
  exact ⟨D,hpos,hD,fun w b β ρ t ht => calibrated_at q₁ q₂ w b β ρ (ht.trans hD) (hf t ht)⟩

#print axioms Reading.quant_sa
#print axioms Reading.quant_norm
#print axioms calibrated_at
#print axioms common_both
end ADM.Slice.Branch.Geometry
