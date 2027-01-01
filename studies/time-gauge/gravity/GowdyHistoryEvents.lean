import GowdyHistory
import GowdyHistoryObservable
import GowdyPhysicalLaw

/-! # Reading a residual-invariant position event at a chosen area

The kinematical lift commutes with the joint history constraint. The
physical projection at that reading reproduces the same Born laws as
the reduced evolution of the vacuum. -/
noncomputable section
namespace ADM.Gowdy.History
open Physical Position₂ MeasureTheory
open Weyl (Time)
open scoped Topology InnerProductSpace ENNReal
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 195000

variable (t : Time) {S : Set (ℕ → ℝ)} (hm : MeasurableSet S)

def eventAt : Space →L[ℂ] Space := gowdy.observable (Real.log t.val) (event hm)

theorem eventAt_read (z : Space) : atArea t (eventAt t hm z) = event hm (atArea t z) :=
  gowdy.read_observable (Real.log t.val) (event hm) z

theorem eventAt_idem (z : Space) : eventAt t hm (eventAt t hm z) = eventAt t hm z := by
  apply (atArea t).injective
  exact (eventAt_read t hm (eventAt t hm z)).trans
    ((congrArg (event hm) (eventAt_read t hm z)).trans
      ((event_idem hm (atArea t z)).trans (eventAt_read t hm z).symm))

theorem eventAt_inner (x y : Space) : ⟪eventAt t hm x,y⟫_ℂ = ⟪x,eventAt t hm y⟫_ℂ := by
  refine ((atArea t).inner_map_map (eventAt t hm x) y).symm.trans ?_
  refine Eq.trans ?_ ((atArea t).inner_map_map x (eventAt t hm y))
  exact (congrArg (fun w : fixed => ⟪w,atArea t y⟫_ℂ) (eventAt_read t hm x)).trans
    ((event_inner hm (atArea t x) (atArea t y)).trans
      (congrArg (fun w : fixed => ⟪atArea t x,w⟫_ℂ) (eventAt_read t hm y).symm))

def liftedEvent : Kin fixed →L[ℂ] Kin fixed := gowdy.lifted (Real.log t.val) (event hm)

theorem liftedEvent_commutes (a : ℝ) (x : Kin fixed) :
    liftedEvent t hm (gowdy.W a x) = gowdy.W a (liftedEvent t hm x) :=
  gowdy.lifted_commutes (Real.log t.val) (event hm) a x

theorem liftedEvent_descends (x : tests fixed) :
    eventAt t hm (gowdy.classOf x) =
      gowdy.classOf (gowdy.applyTest (Real.log t.val) (event hm) x) :=
  gowdy.observable_descends (Real.log t.val) (event hm) x

theorem eventAt_probability (z : Space) :
    (born (observe (atArea t z).val)).map amplitudes S = ENNReal.ofReal (‖eventAt t hm z‖^2) := by
  have hn := (congrArg norm (eventAt_read t hm z).symm).trans
    ((atArea t).norm_map (eventAt t hm z))
  exact (event_probability hm (atArea t z)).trans
    (congrArg (fun u : ℝ => ENNReal.ofReal (u^2)) hn)

theorem vacuum_probability (s : Time) :
    (distribution s t).map amplitudes S =
      ENNReal.ofReal (‖eventAt t hm (vacuumHistory s)‖^2) := by
  exact (congrArg (fun x : fixed => (born (observe x.val)).map amplitudes S)
    (vacuumHistory_at s t).symm).trans (eventAt_probability t hm (vacuumHistory s))

#print axioms eventAt_idem
#print axioms eventAt_inner
#print axioms liftedEvent_commutes
#print axioms liftedEvent_descends
#print axioms vacuum_probability
end ADM.Gowdy.History
