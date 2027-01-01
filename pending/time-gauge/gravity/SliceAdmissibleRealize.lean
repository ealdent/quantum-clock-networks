import SliceAdmissibleRealizeModel
import SliceContinuousEinstein

/-! # A continuum of inverse metric readings in the measured commutator -/
noncomputable section
namespace ADM.Slice.LocalAction.Realize

open Filter Set Pair MeasureTheory Direct
open ContinuousMeter (Readout Admissible Along SmoothFamily)
open ContinuousMeter.Realization.Integral
open Sample.Binary (site)
open Endpoint.TwoSite (Pulses probe periodic)
open scoped Topology ContDiff Classical
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000

namespace Shape
open ContinuousMeter.EinsteinBand (shape shape_norm familyMetric smooth_metric induced_smooth)
open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.TorusAtlas.Clip (Window)
open Quantum.TorusAtlas.Homogeneous (RegularAt path_regular)
open Quantum.Osgood.Static (history)
open ContinuousMeter
variable {s c a r t : ℝ} {u : Atlas s c}

variable (w : Window u a) (b : Gauge u)

/-- The scalar appearing in the spatial bracket at the horizontal center. -/
def inverse : C(Both.Label (bundle w b),ℝ) :=
  Both.forget (b:=bundle w b) ⟨_,EinsteinBand.direction_continuous w b⟩

theorem inverse_value (ξ : Both.Label (bundle w b)) :
    inverse w b ξ = (Real.exp (2*s) * (1 + ξ.2.val * (Real.sqrt 2/2)))⁻¹ :=
  EinsteinBand.direction_eval w b ξ.2

theorem inverse_row (ξ : Both.Label (bundle w b)) :
    EinsteinBand.probe ((jet (horizontal 0) 0).2
      ((fields w b ξ).up (jet (horizontal 0) 0) EinsteinBand.direction)) = inverse w b ξ := by
  rw [(field_info w b ξ).2.1,show jet (horizontal 0) 0 = EinsteinBand.base from rfl,
    EinsteinBand.base_space]
  rfl

theorem inverse_interval :
    ∃ x y : ℝ, x < y ∧ Icc x y ⊆ spectrum ℝ ((meter w b).avg (inverse w b)) := by
  let d := fun r : ℝ => (Real.exp (2*s) * (1 + r * (Real.sqrt 2/2)))⁻¹
  have hd : ContinuousOn d (Icc 0 (a/2)) := by
    apply ContinuousOn.inv₀ (by fun_prop)
    intro r hr
    have hr' := hr.1
    positivity
  have hu : d (a/2) < d 0 := by
    apply (inv_lt_inv₀ (by have := w.pos; positivity) (by positivity)).mpr
    apply mul_lt_mul_of_pos_left _ (Real.exp_pos _)
    have := w.pos
    nlinarith [mul_pos (half_pos this) (by positivity : 0 < Real.sqrt 2/2)]
  refine ⟨_,_,hu,?_⟩
  rw [Both.spectrum_eq (full_cover w b)]
  intro r hr
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc' (half_pos w.pos).le hd hr
  exact ⟨(true,⟨z,hz⟩),(inverse_value w b _).trans he⟩

theorem inverse_commutator (U : Set Surface) (h : ℝ) (ha : horizontal 0 ∈ U)
    (v : Shift.H) :
    let r := Both.marks (bundle w b) U h
    let l := EinsteinBand.direction
    ((r.unit l * r.normal l - r.normal l * r.unit l)
      ((r.acts l).center (horizontal 0 0) EinsteinBand.probe v)).val (horizontal 0) =
      (h:ℂ)^2 • (meter w b).avg (inverse w b) v := by
  dsimp only
  rw [Both.marks_bracket]
  have hg : Admissible (fields w b) (horizontal 0) :=
    (embedding_data w b).at_zero (embedded w b (by simpa using w.pos))
  let r := Both.marks (bundle w b) U h
  exact (r.acts EinsteinBand.direction).right_mark ha hg (r.pulse _) (inverse_row w b) v

theorem genuine_orientations (ξ : Band (bundle w b)) :
    Cone.timeForm (fields w b (true,ξ)) EinsteinBand.base
      ((fields w b (false,ξ)).n EinsteinBand.base) = -1 := by
  have hx : EinsteinBand.base ∈ Multi.common (fields w b) :=
    (common_iff w b _).mpr (EinsteinBand.common w b)
  change Cone.timeForm (fields w b (true,ξ)) EinsteinBand.base
    (-((fields w b (true,ξ)).n EinsteinBand.base)) = -1
  rw [map_neg,Cone.timeForm_normal (hx (true,ξ))]

/-- The continuum is visible on the actual paired and centered action
domain. Global embeddedness is retained for all the required variations. -/
theorem realization (h : ℝ) :
    ClassData (embeddings w b) (fields w b) ∧
    horizontal 0 ∈ embeddings w b ∧
    Paired (embeddings w b) (fields w b) (meter w b) h ∧
    (Both.marks (bundle w b) (embeddings w b) h).Exact ∧
    Function.Injective (meter w b).avg ∧
    ∃ x y : ℝ, x < y ∧ Icc x y ⊆ spectrum ℝ ((meter w b).avg (inverse w b)) :=
  ⟨embedding_data w b,embedded w b (by simpa using w.pos),Both.paired _ _ _,
    Both.exact_marks _ _ _,Both.faithful (full_cover w b),inverse_interval w b⟩

#print axioms inverse_interval
#print axioms inverse_commutator
#print axioms genuine_orientations
#print axioms realization

end Shape
end ADM.Slice.LocalAction.Realize
