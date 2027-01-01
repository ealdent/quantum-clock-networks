import GowdyArealSwitchLaw

/-! # Changing the reference slice in the switched clock -/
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
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (e : Sign) (F : ArealSum.Family E)

open ArealFree (lift lift_ae)

/-- If x and y are respectively the slices at a and 0, the clock switch at q can
be calculated from x at any anchor a. The exceptional sets may depend on q and a. -/
theorem anchor (q a : ℝ) (x y : Packet E)
    (hy : ⇑y =ᵐ[volume] fun l => ArealHilbert.pair ((F.D l).U a 0)
        (e.val*(0-a)/mass l) (x l)) (σ : Bool) :
    ∀ᵐ l : ℝ, ⇑(switch e F q y σ l) =ᵐ[volume]
      fun b => (F.D l).U a b (dial σ x l (q-e.val*(b-a))) := by
  let d := e.val*(0-a)
  have hv := dial_translated σ x y d (fun l => (F.D l).U a 0) hy
  filter_upwards [matrix e F q (dial σ y),hv] with l hh hk
  have ht := lift_ae ((F.D l).U a 0) (shift d (dial σ x l))
  have ha := (pull e q).quasiMeasurePreserving
  unfold switch
  rw [hk] at hh
  filter_upwards [hh,ha.ae ht,ha.ae (shift_ae d (dial σ x l))] with b hb ht' hd
  rw [hb,ht',hd,(F.D l).comp,show q-e.val*b-d=q-e.val*(b-a) by unfold d;ring]

/-- Change coordinates back to the clock reading at the old anchor. -/
theorem law_anchor (q a : ℝ) (x y : Packet E)
    (hy : ⇑y =ᵐ[volume] fun l => ArealHilbert.pair ((F.D l).U a 0)
        (e.val*(0-a)/mass l) (x l)) :
    areaLaw (switch e F q y) = (probability x).map (fun u => a + e.val*(q-u)) := by
  have hv := translated x y (e.val*(0-a)) (fun l => (F.D l).U a 0) hy
  rw [reciprocal,hv,Measure.map_map
    (show Measurable (inverseReading e q) by unfold inverseReading; fun_prop) (by fun_prop)]
  congr 1
  funext u
  simp only [Function.comp_apply,inverseReading]
  linear_combination a*e.property

#print axioms anchor
#print axioms law_anchor

end ADM.Gowdy.ArealSwitch
