import GowdyVolumeChannelKernel
import GowdyVolumeChannelPhysical
import GowdyVolumeConcentrationJoint

/-! # Physical rotor packets and the arbitrary-envelope channel

Separated regulators already track their own impulses without extraction.
On a coherent subsequence the common limiting displacement works uniformly
on a compact set of log areas. -/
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
set_option maxHeartbeats 280000
set_option maxRecDepth 2800


open VolumeKernel (Kernel sample)
open VolumeConcentration (Coherent Separated impulse)
open VolumeRotor (regulator)
open VolumeTrial (state state_norm)

variable {N m : ℕ → ℕ} {δ η : ℕ → ℝ} {hbar : ℝ}
  [∀ i, NeZero (N i)] [∀ i, NeZero (m i)]
  {φ : ℕ → ℕ} {F : VolumeSharp.Plane → ℝ} {K : Kernel} {f g d : ℝ → ℝ}

theorem separated (hs : Separated N m δ η hbar) (hn : Tendsto N atTop atTop)
    (hδ : ∀ n, 0 < δ n) (hη : ∀ n, 0 < η n) (b : ℝ) :
    @Tracks (fun n => VolumeGraph.fixed (VolumeRotor.lattice (N n) (m n) (δ n) (η n) hbar))
      (fun _ => inferInstance) (fun _ => inferInstance) (fun _ => inferInstance)
      (fun n => regulator (N n) (m n) (δ n) (η n) hbar)
      (fun n => state (N n) (m n) (δ n) (η n) hbar)
      (fun n => (N n:ℝ)) (fun _ => b)
      (fun n => impulse (N n) (m n) (δ n) (η n) hbar b) := by
  refine tracks_of_gram_error (fun n => state_norm (N n) (m n) (δ n) (η n) hbar) fun p => ?_
  have he := hs.pair hn hδ hη b 0 p
  simp only [sample,VolumeGramLaw.kernel,sub_zero,add_zero] at he
  exact he

theorem coherent (hc : Coherent N m δ η hbar φ F K f g d) {I : Set ℝ} (hi : IsCompact I) :
    @TracksOn (fun n => VolumeGraph.fixed (VolumeRotor.lattice (N (φ n)) (m (φ n)) (δ (φ n)) (η (φ n)) hbar))
      (fun _ => inferInstance) (fun _ => inferInstance) (fun _ => inferInstance)
      (fun n => regulator (N (φ n)) (m (φ n)) (δ (φ n)) (η (φ n)) hbar)
      (fun n => state (N (φ n)) (m (φ n)) (δ (φ n)) (η (φ n)) hbar)
      (fun n => (N (φ n):ℝ)) d I := by
  refine tracksOn_of_kernel (K := K) (fun n => state_norm (N (φ n)) (m (φ n)) (δ (φ n)) (η (φ n)) hbar)
    hc.compared.observed.overlap ?_ hi
  intro b _ p
  rw [hc.pure b 0 p,sub_zero]

#print axioms separated
#print axioms coherent

end ADM.Gowdy.VolumeChannel
