import SliceSpatialActionFlow

/-! Spatial action, Heisenberg covariance, and the actual reduced metric. -/
noncomputable section
namespace ADM.Slice.NeutralPoint
open Quantum Filter Set MeasureTheory
open scoped Topology Real InnerProductSpace ComplexConjugate
open TorusSpace (Point axis)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window Labels)
open AntiWick (character turn)
open AntiWick.Infinite (AllMode AllOcc neutral component momentum Space End operator operator_inner operator_norm operator_selfAdjoint analyze analyze_sum mode law law_integral_turn)
open TorusUnitary (Path)
open Osgood (Detector TimeContinuous clockK clock_regular atPlanck)
set_option synthInstance.maxHeartbeats 340000
set_option synthInstance.maxSize 3900
set_option maxHeartbeats 1600000
variable {s c a : ℝ} {u : Atlas s c}

open TorusAtlas.Clip (compact)
open Sharp.Free.Clock (point_mem)

variable (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a) (h t : ℝ)

/-- The same clipped field and Hamiltonian on the unrestricted tower. -/
def evolvedFull (x : X) (i k : I) : Space →L[ℂ] Space :=
  view (pathFull β ρ w h) h (pointFull β ρ w h t x i k) t

theorem evolvedFull_zero (x : X) (i k : I) :
    evolvedFull β ρ w h 0 x i k = pointFull β ρ w h 0 x i k :=
  view_zero (pathFull β ρ w h) h (pointFull β ρ w h 0 x i k)

theorem evolvedFull_covariant (d x : X) (i k : I) (v : Space) :
    T d (evolvedFull β ρ w h t x i k v) =
      evolvedFull β ρ w h t (d+x) i k (T d v) := by
  simp only [evolvedFull,view,ContinuousLinearMap.mul_apply,T_pathFull,pointFull_covariant]

theorem evolvedFull_selfAdjoint (x : X) (i k : I) :
    IsSelfAdjoint (evolvedFull β ρ w h t x i k) :=
  view_selfAdjoint (pathFull β ρ w h) h (pointFull_selfAdjoint β ρ w h t x i k) t

theorem evolvedFull_norm (x y : X) (i k : I) :
    ‖evolvedFull β ρ w h t x i k‖ = ‖pointFull β ρ w h t y i k‖ :=
  (view_norm (pathFull β ρ w h) h (pointFull β ρ w h t x i k) t).trans (pointFull_norm β ρ w h t x y i k)

theorem evolvedFull_bound (i k : I) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖evolvedFull β ρ w h t x i k‖ ≤ C :=
  ⟨‖pointFull β ρ w h t 0 i k‖,norm_nonneg _,fun x => (evolvedFull_norm β ρ w h t x 0 i k).le⟩

theorem evolvedFull_compress (x : X) (i k : I) :
    compress neutral.subtypeₗᵢ (evolvedFull β ρ w h t x i k) = evolved β ρ w h t x i k :=
  compress_view (Sharp.Free.path β ρ w h) (pathFull β ρ w h) neutral.subtypeₗᵢ
    (fun _ _ => rfl) h (pointFull β ρ w h t x i k) t

/-- A single constant works for every frame, width, Planck parameter, time and site. -/
theorem pointFull_uniform (w : Window u a) (i k : I) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (h t : ℝ) (x : X),
      ‖pointFull β ρ w h t x i k‖ ≤ C ∧ ‖evolvedFull β ρ w h t x i k‖ ≤ C := by
  obtain ⟨C,hC⟩ := (compact s a).exists_bound_of_continuousOn (weakEntry_cont w 0 i k)
  refine ⟨max 0 C,le_max_left _ _,fun β ρ h t x => ?_⟩
  have hB (z : Labels) : |value β ρ w h t 0 i k z| ≤ C :=
    (Real.norm_eq_abs _).ge.trans (hC _ (point_mem β ρ w t (Real.sqrt h • z)))
  have he : ‖pointFull β ρ w h t 0 i k‖ ≤ max 0 C :=
    (operator_norm _ (value_cont β ρ w h t 0 i k).measurable hB).trans (le_max_right _ _)
  rw [evolvedFull_norm β ρ w h t x 0,pointFull_norm β ρ w h t x 0]
  exact ⟨he,he⟩

#print axioms evolvedFull_zero
#print axioms evolvedFull_covariant
#print axioms evolvedFull_selfAdjoint
#print axioms evolvedFull_norm
#print axioms evolvedFull_compress
#print axioms pointFull_uniform

end ADM.Slice.NeutralPoint
