import SliceTileScale
import SliceTileUniversal
import SliceLocalFormPrice

/-! # Exact physical compression and weak locality for the reduced vacuum history -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Mesh
open Pair Quantum
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open Motion (WaveBounds)
open AntiWick.Infinite (neutral Space End)
open LocalForm (metric)
open NeutralPoint (evolvedFull_compress evolvedFull_interior pointFull_selfAdjoint pathFull pointFull)
variable {s c a : ℝ} {u : Atlas s c}
    {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a} {h : ℝ}
set_option synthInstance.maxHeartbeats 410000
set_option synthInstance.maxSize 5200
set_option maxHeartbeats 1800000
open LocalAction.Torus

abbrev Physical := ↥neutral

/-- Regular extension of the actual physical history on the window. -/
theorem regular_extension (w : Window u a) (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (h : ℝ) :
    ∃ G V : ℝ → Op Physical, TimeTile.Regular G V ∧
      ∀ t, |t| ≤ a → G t = metric β ρ w h t := by
  refine ⟨_,_,scaled_regular neutral.subtypeₗᵢ (pathFull β ρ w h) h
    (pointFull_selfAdjoint β ρ w h 0 0 0 1),?_⟩
  intro t ht
  have hz : |(0:ℝ)| ≤ a := by simpa using w.pos.le
  rw [LocalForm.metric,← evolvedFull_compress,
    evolvedFull_interior β ρ w h ht hz,sub_zero]
  rfl

/-- A single auxiliary space and group work at every resolution and
at every positive Planck scale on the shared physical window. -/
theorem vacuum (w : Window u a) (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (h : ℝ) :
    ∃ (A : ℝ → ℝ → X → Op (Enlarged Physical)) (M : ℝ),
      Realizes (includeState Physical) (translation Physical) A
        (metric β ρ w h) (min a (1/2)) M := by
  obtain ⟨G,V,g,he⟩ := regular_extension w β ρ h
  obtain ⟨M,hm⟩ := realize g
  exact ⟨reading g,M,hm.restrict (lt_min w.pos (by norm_num)) (min_le_right _ _)
    (fun t ht => he t (ht.trans (min_le_left _ _)))⟩
#print axioms regular_extension
#print axioms vacuum

end Mesh

end ADM.Slice
