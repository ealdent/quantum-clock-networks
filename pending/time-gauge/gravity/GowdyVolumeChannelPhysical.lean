import GowdyVolumeChannelUniform
import GowdyVolumePhysicalEmbed

/-! # Equivariance under inclusion of cyclic physical states -/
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


open VolumeGraph (Lattice fixed physical model embed)
variable {N : ℕ} [NeZero N] (B : Lattice N E)

theorem embed_shift (a : ℝ) (x : Kin (fixed B)) :
    embed B (shift a x) = shift a (embed B x) := by
  apply Lp.ext
  filter_upwards [VolumeGraph.embed_ae B (shift a x),shift_ae a x,
    shift_ae a (embed B x),Weyl.shift_ae a (VolumeGraph.embed_ae B x)] with p hp hu hx hy
  rw [hp,hu,hx,hy]

theorem embed_output (v : fixed B) (s t : ℝ) (f : Weyl.H) :
    embed B (output (physical B) v s t f) = output (model B) v.val s t f := by
  rw [output,output,evolved,evolved,embed_shift,VolumePhysical.embed_history,
    embed_shift,VolumePhysical.embed_tensor]

theorem embed_target (v : fixed B) (s t d : ℝ) (f : Weyl.H) :
    embed B (target (physical B) v s t d f) = target (model B) v.val s t d f := by
  rw [target,target,map_smul,VolumePhysical.embed_tensor,VolumeGraph.physical_U]

section Sequence
variable {D : ℕ → Type} [∀ n, NormedAddCommGroup (D n)]
  [∀ n, InnerProductSpace ℂ (D n)] [∀ n, CompleteSpace (D n)]
  {M : ℕ → ℕ} [∀ n, NeZero (M n)]
  {G : ∀ n, Lattice (M n) (D n)} {v : ∀ n, fixed (G n)} {s t d : ℕ → ℝ}

theorem Tracks.ambient (ht : Tracks (fun n => physical (G n)) v s t d) :
    Tracks (fun n => model (G n)) (fun n => (v n).val) s t d := by
  intro p
  have he (n : ℕ) :
      ‖U (physical (G n)) (s n+p) 0 (t n) (v n) -
        phase (p*d n) • U (physical (G n)) (s n) 0 (t n) (v n)‖ =
      ‖U (model (G n)) (s n+p) 0 (t n) (v n).val -
        phase (p*d n) • U (model (G n)) (s n) 0 (t n) (v n).val‖ := by
    rw [← VolumeGraph.physical_U,← VolumeGraph.physical_U]
    rfl
  exact (ht p).congr he

theorem TracksOn.ambient {g : ℝ → ℝ} {I : Set ℝ}
    (h : TracksOn (fun n => physical (G n)) v s g I) :
    TracksOn (fun n => model (G n)) (fun n => (v n).val) s g I :=
  fun t ht => (h t ht).ambient

end Sequence

#print axioms embed_shift
#print axioms embed_output
#print axioms embed_target
#print axioms Tracks.ambient
#print axioms TracksOn.ambient

end ADM.Gowdy.VolumeChannel
