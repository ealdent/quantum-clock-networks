import SliceSpatialActionCovariance

/-! Evolution on the unrestricted Fock space from the same Hamiltonian symbol. -/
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

section Transport
variable {E G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
attribute [local instance] TorusUnitary.Path.realE

/-- The uniqueness theorem transports any time-independent bounded intertwiner. -/
theorem intertwine_U (A : Path E) (B : Path G) (L : E →L[ℂ] G)
    (he : ∀ t v, L (A.H t v) = B.H t (L v)) (κ r t : ℝ) (x : E) :
    L (A.U κ r t x) = B.U κ r t (L x) := by
  have hs : B.Solves κ univ (fun s => L (A.U κ r s x)) := by
    intro z _
    have hd := (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt z
      (A.U_solves κ r x z (mem_univ _))
    change HasDerivAt (fun s => L (A.U κ r s x))
      (L (A.generator κ z (A.U κ r z x))) z at hd
    rw [Path.generator_apply,map_smul,he] at hd
    exact hd
  simpa only [Path.U_self,ContinuousLinearMap.one_apply] using (B.U_unique κ r t hs).symm

theorem view_inner (A : Path E) (h : ℝ) (Y : E →L[ℂ] E) (t : ℝ) (x y : E) :
    ⟪y,view A h Y t x⟫_ℂ = ⟪A.U h⁻¹ 0 t y,Y (A.U h⁻¹ 0 t x)⟫_ℂ := by
  simp only [view,ContinuousLinearMap.mul_apply]
  rw [← ContinuousLinearMap.adjoint_inner_left,A.U_adjoint]

/-- Compression and transport commute if the isometric inclusion intertwines
the dynamics, even when the observable does not preserve the smaller space. -/
theorem compress_view (A : Path E) (B : Path G) (J : E →ₗᵢ[ℂ] G)
    (he : ∀ t v, J (A.H t v) = B.H t (J v)) (h : ℝ) (Y : G →L[ℂ] G) (t : ℝ) :
    compress J (view B h Y t) = view A h (compress J Y) t := by
  have hi (v : E) : J (A.U h⁻¹ 0 t v) = B.U h⁻¹ 0 t (J v) :=
    intertwine_U A B J.toContinuousLinearMap he _ _ _ _
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  rw [compress_apply,ContinuousLinearMap.adjoint_inner_right,view_inner,view_inner,
    compress_apply,ContinuousLinearMap.adjoint_inner_right]
  simp only [LinearIsometry.coe_toContinuousLinearMap,hi]
end Transport

/-- Full anti-Wick quantization of a family of translation-invariant symbols. -/
def wholePath {K : ℝ → Detector} (hK : TimeContinuous K) : Path Space where
  H t := (K t).toProbe.op
  hermitian t := (K t).toProbe.symmetric
  continuous := continuous_iff_continuousAt.mpr fun t => by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [hK t (ε/2) (half_pos hε)] with r hr
    rw [dist_eq_norm]
    exact (AntiWick.Infinite.operator_distance (K r).value (K r).measurable (K r).bounded
      (K t).value (K t).measurable (K t).bounded (K:=ε/2) (fun z => (hr z).le)).trans_lt
        (half_lt_self hε)

theorem T_whole {K : ℝ → Detector} (hK : TimeContinuous K) (κ r t : ℝ) (d : X) (v : Space) :
    T d ((wholePath hK).U κ r t v) = (wholePath hK).U κ r t (T d v) :=
  intertwine_U (wholePath hK) (wholePath hK) (T d).toContinuousLinearMap
    (fun s => T_probe d (K s)) κ r t v

theorem include_whole {K : ℝ → Detector} (hK : TimeContinuous K) (κ r t : ℝ) (v : ↥neutral) :
    (hK.path.U κ r t v).val = (wholePath hK).U κ r t v.val :=
  intertwine_U hK.path (wholePath hK) neutral.subtypeₗᵢ.toContinuousLinearMap
    (fun _ _ => rfl) _ _ _ _

variable (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a) (h : ℝ)

def pathFull : Path Space := wholePath (clock_regular (atPlanck β h) ρ w)

theorem T_pathFull (κ r t : ℝ) (d : X) (v : Space) :
    T d ((pathFull β ρ w h).U κ r t v) = (pathFull β ρ w h).U κ r t (T d v) :=
  T_whole (clock_regular (atPlanck β h) ρ w) κ r t d v

theorem pathFull_restrict (κ r t : ℝ) (v : ↥neutral) :
    ((Sharp.Free.path β ρ w h).U κ r t v).val = (pathFull β ρ w h).U κ r t v.val :=
  include_whole (clock_regular (atPlanck β h) ρ w) κ r t v

#print axioms intertwine_U
#print axioms compress_view
#print axioms T_pathFull
#print axioms pathFull_restrict

end ADM.Slice.NeutralPoint
