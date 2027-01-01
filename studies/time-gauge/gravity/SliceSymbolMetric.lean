import SliceSymbolMetricOperator
import SliceSymbolMetricRecover
import TorusSmoothRaw
import SliceSlopeFrame

/-! # Computing the entire clipped detector directly from an ambient spatial block -/
noncomputable section
namespace ADM.Slice.SymbolMetric
open Quantum
open TorusSpace (R Point eval axis)
open TorusAtlas (Atlas State Ball)
open TorusAtlas.Clip (Window Labels data data_mem time time_mem bound_hom rawQ single radial)
open TorusAtlas.Homogeneous (reading reading_exact reading_shift reading_scale)
open Motion.Readout (detector meter)
open Osgood (Detector shearX atPlanck clockK)
open AntiWick (Invariant)
open AntiWick.Infinite (component physical)
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3900
set_option maxHeartbeats 1400000

variable {s c a r h : ℝ} {u : Atlas s c}

open TorusAtlas (Gauge)
open TorusSpace (avg avg_apply)
open TorusAtlas.Homogeneous (scaleSquared scale_exact)

/-- On a smooth periodic tensor this is exactly the normalized coordinate
    integral, with the same marking as the ADM chart. -/
def averageBlock (B : X → Matrix I I ℝ) (C : Tensor R) : ℝ :=
  (∫ p in (0:ℝ)..2 * Real.pi, ∫ q in (0:ℝ)..2 * Real.pi, ∫ r in (0:ℝ)..2 * Real.pi,
    ∑ i, ∑ k, eval ![p,q,r] (C i k) * B ![p,q,r] i k) / (2 * Real.pi) ^ 3

theorem averageBlock_eq (q C : Tensor R) :
    averageBlock (atPoint q) C = avg (pair C q) := by
  rw [avg_apply]
  simp only [averageBlock,atPoint,Matrix.of_apply,pair,map_sum,map_mul]

/-- The expression only uses the nine spatial entries on one slice. -/
def read (j : Fin 5) (G : Metric) (t : ℝ) : ℝ :=
  averageBlock (block G t) (TorusModuli.basis j) / (averageBlock (block G t) delta / 3)

theorem read_eq (b : Gauge u) (γ : ℝ → TorusAtlas.State) (j : Fin 5) (t : ℝ) :
    read j (Einstein.ambient b γ) t = reading j (u.q (γ t)) := by
  rw [read,block_eq,averageBlock_eq,averageBlock_eq]
  rfl

theorem q_eq_on_box {q q' : Tensor R}
    (he : ∀ x ∈ slopeBox, atPoint q x = atPoint q' x) : q = q' := by
  funext i k
  apply TorusSpace.eval_ext
  intro x
  obtain ⟨y,hy,h⟩ := TorusAtlas.Smooth.fold_cell x
  rw [← h,← h]
  exact congrArg (fun M => M i k) (he y hy)

theorem q_of_box {s' c' : ℝ} {v : Atlas s' c'} {b : Gauge u} {b' : Gauge v}
    {γ γ' : ℝ → TorusAtlas.State} {t r : ℝ}
    (he : ∀ x ∈ slopeBox, block (Einstein.ambient b γ) t x =
      block (Einstein.ambient b' γ') r x) :
    u.q (γ t) = v.q (γ' r) := by
  simp only [block_eq] at he
  exact q_eq_on_box he

variable (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)

/-- A fixed raw label here selects a chart state for each scale. No
    hypothesis that varying the scale at fixed label solves the PDE. -/
def ambient (b : Gauge u) (h : ℝ) (z : Labels) : Metric :=
  Einstein.ambient b (fun t => Sharp.Free.Clock.point β ρ w t (Real.sqrt h • z))

theorem normalization (b : Gauge u) (h t : ℝ) (z : Labels) :
    averageBlock (block (ambient β ρ w b h z) t) delta / 3 =
      Real.exp (2*time s a (s+t)) := by
  rw [ambient,block_eq,averageBlock_eq]
  exact scale_exact (w.inside _ (data_mem β ρ w.pos (time_mem w.pos s (s+t)) _ _))

theorem ambient_read (b : Gauge u) (j : Fin 5) (h t : ℝ) (z : Labels) :
    ((detector a ρ j).dilate (Real.sqrt h)).value z =
      a⁻¹ * read j (ambient β ρ w b h z) t := by
  rw [ambient,read_eq]
  exact reading_eq β ρ w j h t z

#print axioms averageBlock_eq
#print axioms read_eq
#print axioms q_eq_on_box
#print axioms q_of_box
#print axioms normalization
#print axioms ambient_read
end ADM.Slice.SymbolMetric
