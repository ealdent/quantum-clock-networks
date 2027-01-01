import SliceBranchSymbolFields

/-! # Equality with the actual metric, bracket inverse, and normal connection coefficient -/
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

open Pair
open Quantum.TorusAtlas
open Sample.Binary (coord)
open scoped Matrix

/-- The inverse entry is literally the indicated component of Frame.up
applied to the kth coordinate covector at the horizontal jet. -/
theorem up_entry (q : Launch u a j p T ε γ) (b : Gauge u) (x : X) (i k : I) (t : ℝ) :
    (Einstein.segmentFrame b (Signal.segment q)).up (jet (horizontal t) x) (coord k) i =
      (inverse u x i k).value (γ t) := by
  rw [Einstein.segmentFrame, Einstein.up_eq]
  have he : Einstein.components (coord k) = Pi.single k 1 := by
    funext m
    change (Pi.single m 1 : X) k = _
    simp [Pi.single_apply,eq_comm]
  rw [he,Matrix.mulVec_single_one]
  rfl

/-- Koszul computation in the signed unit-normal frame supplies the
same extrinsic curvature as the unshifted canonical momentum. -/
theorem connection_entry (q : Launch u a j p T ε γ) (b : Gauge u)
    (ht : |t| ≤ T) (x : X) (i k : I) :
    Spacetime.Geometry.connection b γ t x none (some i) (some k) =
      (extrinsic u x i k).value (γ t) := by
  have h := q.clock.adm b (q.inside ht)
  rw [Spacetime.Geometry.connection_eq h,Spacetime.lc_eq (Spacetime.evolution h),
      Spacetime.start]
  rfl

/-- All components use a common reconstructed input. The first two
equations read the frame used in the constraint algebra. The third reads
its signed unit-normal connection on the actual Einstein path. -/
structure Represents (w : Window u a) (ρ : TorusQuantum.Width) (τ : Stamp)
    (z : Labels) (f : Frame) (b : Gauge u) (γ : ℝ → TorusAtlas.State) (t : ℝ) : Prop where
  lower : ∀ (x : X) (i k : I),
    ((spatial u x i k).detector w ρ τ).value z =
      f.g (t,x) (tiltAxis (some i)) (tiltAxis (some k))
  upper : ∀ (x : X) (i k : I),
    ((inverse u x i k).detector w ρ τ).value z =
      f.up (jet (horizontal t) x) (coord k) i
  normal : ∀ (x : X) (i k : I),
    ((extrinsic u x i k).detector w ρ τ).value z =
      Spacetime.Geometry.connection b γ t x none (some i) (some k)

theorem represents (q : Launch u a j p T ε γ) (w : Window u a) (b : Gauge u)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (τ : Stamp)
    (ht : |t| ≤ T) (hτ : τ.read (label β ρ γ t) = t) :
    Represents w ρ τ (label β ρ γ t) (Einstein.segmentFrame b (Signal.segment q)) b γ t := by
  constructor
  · intro x i k
    rw [Reading.at_launch _ w ρ τ q β ht hτ]
    simpa only [Fiber.covSignal,clipped_eq ht] using
      (Signal.spatial b γ T x i k t).symm
  · intro x i k
    rw [Reading.at_launch _ w ρ τ q β ht hτ,up_entry q]
  · intro x i k
    rw [Reading.at_launch _ w ρ τ q β ht hτ,connection_entry q b ht]

/-- For any given slice the symbols are independent of both candidate
launches and gauges. No hypothesis of branch separation is needed. -/
theorem fixed_both (q₁ : Launch u a j p₁ T₁ ε₁ γ₁) (q₂ : Launch u a j p₂ T₂ ε₂ γ₂)
    (w : Window u a) (b : Gauge u) (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (ht : |t| ≤ min T₁ T₂) :
    Represents w ρ (fixed t) (label β ρ γ₁ t) (Multi.vacuum q₁ q₂ b false) b γ₁ t ∧
    Represents w ρ (fixed t) (label β ρ γ₂ t) (Multi.vacuum q₁ q₂ b true) b γ₂ t :=
  ⟨represents q₁ w b β ρ (fixed t) (le_min_iff.mp ht).1 rfl,
   represents q₂ w b β ρ (fixed t) (le_min_iff.mp ht).2 rfl⟩

#print axioms up_entry
#print axioms connection_entry
#print axioms represents
#print axioms fixed_both
end ADM.Slice.Branch.Geometry
