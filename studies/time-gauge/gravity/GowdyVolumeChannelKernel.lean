import GowdyVolumeChannelGram
import GowdyVolumeChannelUniform
import GowdyVolumeKernelCompact

/-! # Passing to every compact interval from a pure limiting Gram kernel -/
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


open VolumeKernel (Kernel Converges flat)

/-- Gram samples in offsets relative to the packet's signed carrier. -/
def gram (A : Model E) (v : E) (s : ℝ) : Kernel :=
  fun b p q => ⟪U A (s+p) 0 b v,U A (s+q) 0 b v⟫_ℂ

section Sequence
variable {D : ℕ → Type} [∀ n, NormedAddCommGroup (D n)]
  [∀ n, InnerProductSpace ℂ (D n)] [∀ n, CompleteSpace (D n)]
variable {A : ∀ n, Model (D n)} {v : ∀ n, D n} {s : ℕ → ℝ} {d : ℝ → ℝ} {I : Set ℝ}
variable {K : Kernel}

theorem tracksOn_of_kernel (hv : ∀ n, ‖v n‖ = 1)
    (hk : Converges (fun n => gram (A n) (v n) (s n)) K)
    (hd : ∀ b ∈ I, ∀ p, K b 0 p = phase (p*d b)) (hi : IsCompact I) :
    TracksOn A v s d I := by
  intro t ht
  refine tracks_of_gram_error hv fun p => ?_
  have hc := hi.prod (isCompact_singleton (x := ((0:ℝ),p)))
  have hu := tendstoLocallyUniformly_iff_forall_isCompact.mp hk _ hc
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu ε hε] with n hn
  have h := hn (t n,0,p) ⟨ht n,rfl⟩
  simp only [flat,gram,add_zero,hd _ (ht n) p] at h
  rw [dist_comm,dist_eq_norm] at h
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _)]
  exact h

end Sequence

#print axioms gram
#print axioms tracksOn_of_kernel

end ADM.Gowdy.VolumeChannel
