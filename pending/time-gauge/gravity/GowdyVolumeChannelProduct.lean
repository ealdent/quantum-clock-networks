import GowdyVolumeChannelLaw
import GowdyVolumeRotorDistance

/-! # A product approximant in the original momentum and volume coordinates -/
noncomputable section
namespace ADM.Gowdy.VolumeChannel
open Filter Set VolumeProp
open History VolumeFlow MeasureTheory
open Weyl (phase W)
open ArealFourier (tensor fourier)
open ArealWindow (law event)
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]


open VolumeRotor (Product tensor_product separation separation_le)

theorem target_product (A : Model E) (v : E) (s t d : ℝ) (f : Weyl.H) :
    Product (shift s (target A v s t d f)) := by
  rw [target,map_smul,← ArealFree.W_shift,ArealFourier.W_tensor]
  exact (tensor_product _ _).smul (z := fun _ => phase (3/4*t*s))
    (Lp.coeFn_smul _ _)

theorem fourier_product {x : Kin E} (hx : Product x) : Product (fourier x) := by
  obtain ⟨f,v,rfl⟩ := hx
  rw [ArealFourier.fourier_tensor]
  exact tensor_product _ _

section Sequence
variable {D : ℕ → Type} [∀ n, NormedAddCommGroup (D n)]
  [∀ n, InnerProductSpace ℂ (D n)] [∀ n, CompleteSpace (D n)]
variable {A : ∀ n, Model (D n)} {v : ∀ n, D n} {s t d : ℕ → ℝ}

theorem Tracks.separation (ht : Tracks A v s t d) (hv : ∀ n, ‖v n‖ = 1)
    (f : Weyl.H) :
    Tendsto (fun n => VolumeRotor.separation (VolumeChannel.evolved (A n) (v n) (s n) (t n) f)) atTop (𝓝 0) :=
  squeeze_zero (fun _ => Metric.infDist_nonneg) (fun n =>
    separation_le _ (target_product (A n) (v n) (s n) (t n) (d n) f)) (ht.evolved hv f)

theorem Tracks.slice_separation (ht : Tracks A v s t d) (hv : ∀ n, ‖v n‖ = 1)
    (f : Weyl.H) :
    Tendsto (fun n => VolumeRotor.separation (slice (A n) (t n) (shift (s n) (tensor f (v n)))))
      atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => Metric.infDist_nonneg) (fun n => ?_) (ht.evolved hv f)
  have h := separation_le (fourier (VolumeChannel.evolved (A n) (v n) (s n) (t n) f))
    (fourier_product (target_product (A n) (v n) (s n) (t n) (d n) f))
  rw [← map_sub,LinearIsometryEquiv.norm_map] at h
  exact h

end Sequence

#print axioms target_product
#print axioms fourier_product
#print axioms Tracks.separation
#print axioms Tracks.slice_separation

end ADM.Gowdy.VolumeChannel
