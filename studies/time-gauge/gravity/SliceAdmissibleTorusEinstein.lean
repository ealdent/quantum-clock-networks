import SliceAdmissibleTorus
import SliceContinuousEinsteinJoint

/-! # The equivariant admissible class for Einstein frames -/
noncomputable section
namespace ADM.Slice.LocalAction.Torus
open Endpoint.TwoSite ContinuousMeter Filter Set
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3600
set_option maxHeartbeats 1000000

open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.TorusAtlas.Clip (Window)
open Quantum.TorusAtlas.Homogeneous (RegularAt)
open Quantum.Motion.Moving (Segment)

variable {Ω : Type} {F : Ω → Frame} {s c a t ε T : ℝ} {u : Atlas s c}
  {b : Gauge u} {γ : ℝ → Quantum.TorusAtlas.State}

def spatial : Deck := fun i => (0,step i)

theorem horizontal_mem (h : ∀ x, jet (horizontal t) x ∈ Multi.common F) :
    horizontal t ∈ U F spatial := by
  refine ⟨horizontal_smooth _,?_,h⟩
  intro i x
  simp [horizontal,spatial]

/-- Periodicity of a single chart. Normals outside the patch need not
be defined geometrically, so only the values on the patch are compared. -/
structure SpatialFrame (f : Frame) : Prop where
  patch : ∀ i z, z + (spatial i,0) ∈ f.dom ↔ z ∈ f.dom
  normal : ∀ i z, z ∈ f.dom → f.n (z + (spatial i,0)) = f.n z

theorem periodic_of_spatial (h : ∀ ξ, SpatialFrame (F ξ)) : Periodic F spatial := by
  constructor
  · intro i z
    exact ⟨fun ha ξ => ((h ξ).patch i z).mp (ha ξ),fun ha ξ => ((h ξ).patch i z).mpr (ha ξ)⟩
  · exact fun i z hz ξ => (h ξ).normal i z (hz ξ)

/-- Periodicity of the ambient metric and invariance of the event patch
are inherited by the entire open condition on immersion jets. -/
theorem spatial_of_metric (g : Metric) (O : Set V) (T : V) (ho : IsOpen O)
    (hg : ContDiffOn ℝ ∞ g O) (hs : ∀ p ∈ O, ∀ v w : V, g p v w = g p w v)
    (hp : ∀ i p, p + spatial i ∈ O ↔ p ∈ O)
    (hm : ∀ i p, g (p + spatial i) = g p) :
    SpatialFrame (Lorentz.frame g O T ho hg hs) := by
  constructor
  · intro i z
    change z + (spatial i,0) ∈ Lorentz.locus g O (fun _ => T) ↔
      z ∈ Lorentz.locus g O (fun _ => T)
    simp only [Lorentz.locus,Set.mem_setOf_eq,Lorentz.Spacelike,Lorentz.lengthSq,
      Lorentz.residual,Lorentz.parallel,Lorentz.up,Lorentz.induced,Prod.fst_add,
      Prod.snd_add,add_zero,hp,hm]
  · intro i z _
    change Lorentz.normal g (fun _ => T) (z + (spatial i,0)) =
      Lorentz.normal g (fun _ => T) z
    simp only [Lorentz.normal,Lorentz.lengthSq,Lorentz.residual,Lorentz.parallel,
      Lorentz.up,Lorentz.induced,Prod.fst_add,Prod.snd_add,add_zero,hm]

/-- Uses the actual chart metric, including lapse and shift. No spatial
homogeneity is required. -/
theorem frame_spatial (hr : ∀ t ∈ Ioo (-ε) ε, RegularAt b γ t) :
    SpatialFrame (Einstein.frame b γ ε hr) := by
  apply spatial_of_metric
  · intro i p
    simp [Einstein.events,spatial]
  · intro i p
    rw [show p + spatial i = (p.1,p.2 + step i) from Prod.ext (add_zero p.1) rfl]
    exact Einstein.ambient_periodic b γ p.1 p.2 i

theorem segment_spatial (b : Gauge u) (q : Segment u a T ε γ) :
    SpatialFrame (Einstein.segmentFrame b q) :=
  frame_spatial (Einstein.segment_regular b q)

open EinsteinBand

theorem band_periodic (w : Window u a) (b : Gauge u) :
    Periodic (frames w b) spatial :=
  periodic_of_spatial fun ξ => frame_spatial (regular w b ξ)

theorem band_horizontal (w : Window u a) (b : Gauge u) (ht : |t| < a) :
    horizontal t ∈ U (frames w b) spatial :=
  horizontal_mem fun x ξ => Einstein.jet_mem (regular w b ξ) (abs_lt.mp ht) x

theorem band_margin (w : Window u a) (b : Gauge u) (ht : |t| < a) :
    Ripple.Margin (frames w b) (horizontal t) :=
  margin (family w b) (band_periodic w b) (band_horizontal w b ht)

theorem band_stays (w : Window u a) (b : Gauge u) (ht : |t| < a) {P : X → ℝ}
    (hp : ContDiff ℝ ∞ P) (hP : periodic P) :
    Stays (U (frames w b) spatial) (frames w b) (horizontal t) P :=
  stays (family w b) (band_periodic w b) (band_horizontal w b ht) hp hP

#print axioms spatial_of_metric
#print axioms frame_spatial
#print axioms segment_spatial
#print axioms band_periodic
#print axioms band_margin
#print axioms band_stays
end ADM.Slice.LocalAction.Torus
