import SliceMultiVacuum
import SliceBranchMeter

/-! # Bounded continuous phase-space detectors by reconstructing homogeneous ADM data -/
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

/-- A simultaneous indication of the scale offset. It may be supplied as a
constant, or inferred from the canonical label. -/
structure Stamp where
  read : Labels → ℝ
  cont : Continuous read
  inv : ∀ i, AntiWick.Invariant (AntiWick.Infinite.component i) read

def fixed (t : ℝ) : Stamp := ⟨fun _ => t,continuous_const,fun _ _ _ => rfl⟩

/-- Keep exactly the ten real canonical shear coordinates. Clipping ensures
that every label, including a nonsummable label, defines admissible data. -/
def data (s a : ℝ) (ρ : TorusQuantum.Width) (τ : Stamp) (z : Labels) : TorusAtlas.State :=
  (s + clipped a (τ.read z),
   ((fun k => clipped a (shearX ρ (z (.inl k)))),0),
   ((fun k => clipped a (shearP ρ (z (.inl k)))),0))

theorem data_cont (s a : ℝ) (ρ : TorusQuantum.Width) (τ : Stamp) :
    Continuous (data s a ρ τ) := by
  refine (continuous_const.add ((clipped_continuous a).comp τ.cont)).prodMk
    ((Continuous.prodMk (continuous_pi fun k => ?_) continuous_const).prodMk
      (Continuous.prodMk (continuous_pi fun k => ?_) continuous_const))
  · exact (clipped_continuous a).comp ((shearX ρ).continuous.comp (continuous_apply _))
  · exact (clipped_continuous a).comp ((shearP ρ).continuous.comp (continuous_apply _))

theorem data_mem (s : ℝ) (ha : 0 < a) (ρ : TorusQuantum.Width) (τ : Stamp) (z : Labels) :
    data s a ρ τ z ∈ compactSet s a := by
  have he : TorusAtlas.weaken (data s a ρ τ z) = data s a ρ τ z := by
    simp [TorusAtlas.weaken,TorusAtlas.both_apply,data]
  rw [← he]
  apply mem_compactSet
  rw [domain_iff]
  have h (r : ℝ) : |clipped a r| ≤ a := abs_le.mpr (clipped_mem ha.le r)
  simp only [data,add_sub_cancel_left,norm_zero]
  exact ⟨h _,⟨(pi_norm_le_iff_of_nonneg ha.le).mpr fun i =>
    by rw [Real.norm_eq_abs]; exact h _,ha.le⟩,
    (pi_norm_le_iff_of_nonneg ha.le).mpr fun i =>
    by rw [Real.norm_eq_abs]; exact h _,ha.le⟩

theorem data_turn (s a : ℝ) (ρ : TorusQuantum.Width) (τ : Stamp) (i : I) (r : ℝ)
    (z : Labels) : data s a ρ τ (AntiWick.turn (AntiWick.Infinite.component i) r z) = data s a ρ τ z := by
  rw [data,data,τ.inv i r z]
  simp [AntiWick.turn,Bargmann.phase,AntiWick.Infinite.component]

/-- Exact on every homogeneous launch in the prescribed radius.
No particular choices of wave widths or density of labels enter. -/
theorem data_exact (q : Launch u a j p T ε γ) (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (τ : Stamp) (ht : |t| ≤ T) (hτ : τ.read (label β ρ γ t) = t) :
    data s a ρ τ (label β ρ γ t) = γ t := by
  obtain ⟨_,⟨hx,_⟩,hp,_⟩ := domain_iff.mp (q.segment.in_domain ht)
  obtain ⟨hq,hm⟩ := q.segment.pure ht
  have h (f : Fin 5 → ℝ) (hf : ‖f‖ ≤ a) (k : Fin 5) : clipped a (f k) = f k :=
    clipped_eq (by rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm f k).trans hf)
  rw [data,hτ,clipped_eq (ht.trans q.segment.interval)]
  refine Prod.ext (q.segment.scale ht).symm (Prod.ext (Prod.ext ?_ hq.symm) (Prod.ext ?_ hm.symm))
  · funext k
    simp only [label,shearX_canonical,h _ hx]
  · funext k
    simp only [label,shearP_canonical,h _ hp]

/-- A geometric quantity on the genuine atlas ball. -/
structure Reading (u : Atlas s c) where
  value : TorusAtlas.State → ℝ
  cont : ∀ d, Ball s u.t d → ContinuousAt value d

namespace Reading
variable (F : Reading u) (w : Window u a) (ρ : TorusQuantum.Width) (τ : Stamp)

include w in
theorem on_compact : ContinuousOn F.value (compactSet s a) :=
  fun d hd => (F.cont d (w.inside _ (compact_subset s a hd))).continuousWithinAt

include w in
theorem cont_phase : Continuous (fun z => F.value (data s a ρ τ z)) :=
  (F.on_compact w).comp_continuous (data_cont s a ρ τ) (data_mem s w.pos ρ τ)

def detector (F : Reading u) (w : Window u a) (ρ : TorusQuantum.Width) (τ : Stamp) : Detector where
  value := fun z => F.value (data s a ρ τ z)
  measurable := (F.cont_phase w ρ τ).measurable
  cap := Classical.choose ((compact s a).exists_bound_of_continuousOn (F.on_compact w))
  bounded z := by
    rw [← Real.norm_eq_abs]
    exact Classical.choose_spec ((compact s a).exists_bound_of_continuousOn (F.on_compact w)) _
      (data_mem s w.pos ρ τ z)
  invariant i r z := congrArg F.value (data_turn s a ρ τ i r z)

theorem continuous : Continuous (F.detector w ρ τ).value := F.cont_phase w ρ τ

theorem at_launch (q : Launch u a j p T ε γ) (β : ScaleTT.Frame)
    (ht : |t| ≤ T) (hτ : τ.read (label β ρ γ t) = t) :
    (F.detector w ρ τ).value (label β ρ γ t) = F.value (γ t) :=
  congrArg F.value (data_exact q β ρ τ ht hτ)

theorem fixed_at (q : Launch u a j p T ε γ) (β : ScaleTT.Frame)
    (ht : |t| ≤ T) :
    (F.detector w ρ (fixed t)).value (label β ρ γ t) = F.value (γ t) :=
  F.at_launch w ρ (fixed t) q β ht rfl

end Reading
#print axioms data_mem
#print axioms data_exact
#print axioms Reading.continuous
#print axioms Reading.fixed_at
end ADM.Slice.Branch.Geometry
