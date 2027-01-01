import GowdyVolumeUnitaryLinear

/-! # The isometry and its probability law on unrestricted data -/
noncomputable section
namespace ADM.Gowdy.VolumeUnitary
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

section Extension
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
  {D : Submodule ℂ X} (L : D →ₗᵢ[ℂ] Y) (h : Dense (D : Set X))

def extend (h : Dense (D : Set X)) : X →ₗᵢ[ℂ] Y :=
  let T := L.toContinuousLinearMap.extend D.subtypeL h.denseRange_val
    D.subtypeₗᵢ.isometry.isUniformInducing
  ⟨T.toLinearMap,fun x => by
    refine h.denseRange_val.induction_on (p := fun y => ‖T y‖ = ‖y‖) x
      (isClosed_eq T.continuous.norm continuous_norm) ?_
    intro v
    have he : T v.val = L v := ContinuousLinearMap.extend_eq L.toContinuousLinearMap
      D.subtypeL h.denseRange_val D.subtypeₗᵢ.isometry.isUniformInducing v
    exact (congrArg norm he).trans (L.norm_map v)⟩

theorem extend_agrees (v : D) : extend L h v.val = L v :=
  ContinuousLinearMap.extend_eq L.toContinuousLinearMap D.subtypeL h.denseRange_val
    D.subtypeₗᵢ.isometry.isUniformInducing v

end Extension
open History MeasureTheory Set VolumeFlow VolumeProp VolumeTrace VolumeCrossing
open VolumeChart VolumeCurrent
open scoped InnerProductSpace ENNReal
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {A : Model E} (G : Factor A F) {x z : Kin E} {R : ℝ}

def chart (c : ℝ) : Kin E →ₗᵢ[ℂ] Kin (Fibre E F) := extend (traceCore G c) core_dense

theorem chart_core (c : ℝ) (v : core (E := E)) : chart G c v.val = onCore G c v :=
  extend_agrees (traceCore G c) core_dense v

theorem chart_ae (c : ℝ) (hR : 0 ≤ R) (hz : TimesK z x) (hx : Band R x) (hb : Band R z) :
    ⇑(chart G c x) =ᵐ[volume] pair G R x z c := by
  let v : core (E := E) := ⟨x,z,hz,R,hR,hx,hb⟩
  change ⇑(chart G c v.val) =ᵐ[volume] _
  rw [chart_core]
  exact onCore_ae G c v hR hz hx hb

theorem chart_event (c : ℝ) {S : Set ℝ} (hS : MeasurableSet S) (x : Kin E) :
    ‖ArealWindow.event hS (chart G c x)‖^2 = ‖(crossing A c).event hS x‖^2 := by
  refine core_dense.denseRange_val.induction_on (p := fun y =>
    ‖ArealWindow.event hS (chart G c y)‖^2 = ‖(crossing A c).event hS y‖^2) x
    (isClosed_eq (((ArealWindow.event hS).continuous.comp (chart G c).continuous).norm.pow 2)
      (((crossing A c).event hS).continuous.norm.pow 2)) ?_
  intro v
  rw [chart_core]
  exact onCore_event G c v hS

theorem chart_law (c : ℝ) (x : Kin E) :
    ArealWindow.law (chart G c x) = (crossing A c).μ x := by
  ext S hS
  rw [ArealWindow.law_apply hS,VolumeSpectral.Family.event_law _ hS,chart_event]

#print axioms extend
#print axioms extend_agrees
#print axioms chart
#print axioms chart_core
#print axioms chart_ae
#print axioms chart_event
#print axioms chart_law

end ADM.Gowdy.VolumeUnitary
