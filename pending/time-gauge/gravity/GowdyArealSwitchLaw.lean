import GowdyArealSwitchRange

/-! # Area statistics at a chosen value of the quantum clock -/
noncomputable section
namespace ADM.Gowdy.ArealSwitch
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory ArealHilbert ArealCovariant
open ArealReadout (position)
open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable (e : Sign) (F : ArealSum.Family E)

open ArealNested

def inverseReading (q u : ℝ) := e.val*(q-u)

theorem inverseReading_axis (q b : ℝ) : inverseReading e q (q-e.val*b) = b := by
  unfold inverseReading
  linear_combination b*e.property

theorem event_view {S : Set ℝ} (hS : MeasurableSet S) (q : ℝ) (x : Packet E) :
    event hS (view e F q x) =
      view e F q (event (hS.preimage
        (show Measurable (inverseReading e q) by unfold inverseReading; fun_prop)) x) := by
  have hm : Measurable (inverseReading e q) := by unfold inverseReading; fun_prop
  have hT := hS.preimage hm
  apply Lp.ext
  filter_upwards [event_ae_ae hS (view e F q x),matrix e F q x,
    matrix e F q (event hT x),event_ae_ae hT x] with l hy hx hz hv
  apply Lp.ext
  filter_upwards [hy,hx,hz,(pull e q).quasiMeasurePreserving.ae hv] with b hw hh hu hn
  rw [hw,hu,hn]
  have hmem : q-e.val*b ∈ inverseReading e q ⁻¹' S ↔ b ∈ S := by
    rw [Set.mem_preimage,inverseReading_axis]
  by_cases hb : b ∈ S
  · rw [Set.indicator_of_mem hb,Set.indicator_of_mem (hmem.mpr hb),hh]
  · rw [Set.indicator_of_notMem hb,Set.indicator_of_notMem (mt hmem.mp hb),map_zero]

theorem law_view (q : ℝ) (x : Packet E) :
    law (view e F q x) = (law x).map (inverseReading e q) := by
  have hm : Measurable (inverseReading e q) := by unfold inverseReading; fun_prop
  ext S hS
  rw [Measure.map_apply hm hS,law_apply hS,law_apply (hS.preimage hm),
    event_view,LinearIsometryEquiv.norm_map]

def areaLaw (y : Bool → Packet E) := law (y true) + law (y false)

theorem reciprocal [CompleteSpace E] (q : ℝ) (x : Packet E) :
    areaLaw (switch e F q x) = (probability x).map (inverseReading e q) := by
  unfold areaLaw switch probability
  rw [law_view,law_view,Measure.map_add _ _
    (show Measurable (inverseReading e q) by unfold inverseReading; fun_prop)]

theorem step_law (d : ℝ) (x : Packet E) :
    law (step F d x) = (law x).map (fun b => b+d) :=
  law_translate d (area_translate F d x)

#print axioms inverseReading_axis
#print axioms event_view
#print axioms law_view
#print axioms reciprocal
#print axioms step_law

end ADM.Gowdy.ArealSwitch
