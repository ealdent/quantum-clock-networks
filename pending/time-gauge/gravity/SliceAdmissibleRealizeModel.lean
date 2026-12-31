import SliceAdmissibleRealizeCurve
import SliceAdmissibleRealizeSpectrum

/-! # Exact Einstein histories on the two full shape intervals -/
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

/-- Each half-line reaches every shape, including both endpoints, at
points away from the jump in orientation. -/
def bundle : Bundle where
  F := curve w b
  K := Icc 0 (a/2)
  p r := min (a/2) (max 0 (|r| - 1))
  hp := by fun_prop
  inside r := ⟨le_min (half_pos w.pos).le (le_max_left _ _),min_le_left _ _⟩
  compact := isCompact_Icc
  opens := curve_open w b
  smooth := curve_smooth w b

theorem full_cover : Both.CoversBoth (bundle w b) := by
  rintro ⟨i,ξ⟩
  obtain ⟨h₁,h₂⟩ := ξ.property
  change 0 ≤ ξ.val at h₁
  change ξ.val ≤ a/2 at h₂
  have hp : 0 < ξ.val + 1 := by linarith
  cases i
  · refine ⟨ξ.val + 1,hp.ne',Prod.ext ?_ (Subtype.ext ?_)⟩
    · simp [Both.sample,BinaryCell.tag,not_le.mpr hp]
    · change min (a/2) (max 0 (|ξ.val+1|-1)) = ξ.val
      rw [abs_of_pos hp,add_sub_cancel_right,max_eq_right h₁,min_eq_right h₂]
  · refine ⟨-(ξ.val + 1),(neg_lt_zero.mpr hp).ne,Prod.ext ?_ (Subtype.ext ?_)⟩
    · simp [Both.sample,BinaryCell.tag]
      linarith
    · change min (a/2) (max 0 (|-(ξ.val+1)|-1)) = ξ.val
      rw [abs_neg,abs_of_pos hp,add_sub_cancel_right,max_eq_right h₁,min_eq_right h₂]

theorem original : frames (bundle w b) = EinsteinBand.frames w b :=
  funext (curve_band w b)

theorem original_paired (U : Set Surface) (h : ℝ) :
    Paired U (EinsteinBand.frames w b) (instrument (bundle w b)) h := by
  rw [← original w b]
  exact paired _ _ _

theorem original_marks (U : Set Surface) (h : ℝ) :
    ∃ r : Marks U (EinsteinBand.frames w b) (instrument (bundle w b)) h, r.Exact := by
  rw [← original w b]
  exact ⟨_,exact_marks _ _ _⟩

abbrev fields := Both.geometry (bundle w b)
abbrev meter := Both.device (bundle w b)
abbrev immersions := Torus.U (fields w b) Torus.spatial
abbrev embeddings := Torus.EU (fields w b) Torus.spatial

theorem field_info (ξ : Both.Label (bundle w b)) :
    (fields w b ξ).g = (EinsteinBand.frames w b ξ.2).g ∧
    (fields w b ξ).up = (EinsteinBand.frames w b ξ.2).up ∧
    (fields w b ξ).n = if ξ.1 then (EinsteinBand.frames w b ξ.2).n
      else -(EinsteinBand.frames w b ξ.2).n := by
  unfold fields Both.geometry
  rw [original w b]
  cases ξ with | mk i η => cases i <;> exact ⟨rfl,rfl,rfl⟩

/-- The two sheets have identical metrics, and changing the sign of
the normal leaves the vacuum equation untouched. -/
theorem einstein (ξ : Both.Label (bundle w b)) (ht : |t| < a) (x : X) (v l : V) :
    Quantum.TorusAtlas.Spacetime.Geometry.ricci b (history s (shape ξ.2.val)) t x v l =
      3*c^2/16 * (fields w b ξ).g (t,x) v l := by
  rw [(field_info w b ξ).1]
  exact EinsteinBand.einstein w b ξ.2 ht x v l

theorem common_iff (z : Jet) :
    z ∈ Multi.common (fields w b) ↔ z ∈ Multi.common (EinsteinBand.frames w b) := by
  rw [← original w b]
  exact Both.patch_iff _

theorem spatial : Torus.Periodic (fields w b) Torus.spatial := by
  have hp := Torus.band_periodic w b
  constructor
  · intro i z
    rw [common_iff,common_iff]
    exact hp.patch i z
  intro i z hz ξ
  have he := hp.normal i z ((common_iff w b _).mp hz) ξ.2
  rw [(field_info w b ξ).2.2]
  split
  · exact he
  · exact congrArg Neg.neg he

theorem embedded (ht : |t| < a) : horizontal t ∈ embeddings w b :=
  Torus.EU.horizontal_mem fun x =>
    (common_iff w b _).mpr ((Torus.band_horizontal w b ht).2.2 x)

theorem immersion_data : ClassData (immersions w b) (fields w b) :=
  Torus.U.data (Both.smooth_geometry _) (spatial w b)

theorem embedding_data : ClassData (embeddings w b) (fields w b) :=
  Torus.EU.data (Both.smooth_geometry _) (spatial w b)

theorem model (U : Set Surface) (h : ℝ) :
    Paired U (fields w b) (meter w b) h ∧
      ∃ r : Marks U (fields w b) (meter w b) h, r.Exact :=
  ⟨Both.paired _ _ _,_,Both.exact_marks _ _ _⟩

#print axioms full_cover
#print axioms original_paired
#print axioms original_marks
#print axioms einstein
#print axioms embedded
#print axioms immersion_data
#print axioms embedding_data
#print axioms model

end Shape
end ADM.Slice.LocalAction.Realize
