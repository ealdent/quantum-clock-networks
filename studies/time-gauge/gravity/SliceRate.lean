import SliceCountable

/-! # A regular reading of a possibly singular metric commutes with its rate -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open MeasureTheory Pair
open scoped Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {G : Pair.Field E} {g : ℝ → X → Block E} {f : Frame} {t s : ℝ}
  {F H : X → Op E} {Y : ℝ → Op E} {y : Op E} {b m : ℝ}

variable [CompleteSpace E] {v : ℝ → Op E} {I : Set ℝ}

/-- Even if metric realizations are missing at a null set of times,
the rate commutes on the entire closed observation interval. -/
theorem Fits.rate (hI : I ⊆ closure (interior I))
    (hr : ∀ᵐ r ∂volume.restrict (interior I), Fits G g r (Y r))
    (hd : ∀ r ∈ I, HasDerivAt Y (v r) r) (hv : ContinuousOn v I) :
    ∀ r ∈ I, Commute (Y r) (v r) := by
  have hy : ContinuousOn Y I := fun r h => (hd r h).continuousAt.continuousWithinAt
  have ha : (fun r => Y r * v r) =ᵐ[volume.restrict (interior I)] (fun r => v r * Y r) := by
    filter_upwards [hr,ae_restrict_mem isOpen_interior.measurableSet,
      (Fits.countable G g Y v).ae_notMem (volume.restrict (interior I))] with r h h' hn
    exact of_not_not fun k => hn ⟨h,hd r (interior_subset h'),k⟩
  have he := Measure.eqOn_open_of_ae_eq ha isOpen_interior ((hy.mul hv).mono interior_subset)
    ((hv.mul hy).mono interior_subset)
  intro r h
  exact he.of_subset_closure (hy.mul hv) (hv.mul hy) interior_subset hI h

theorem Fits.closedRate {a b : ℝ} (hab : a < b)
    (hr : ∀ᵐ r ∂volume.restrict (Ioo a b), Fits G g r (Y r))
    (hd : ∀ r ∈ Icc a b, HasDerivAt Y (v r) r) (hv : ContinuousOn v (Icc a b)) :
    ∀ r ∈ Icc a b, Commute (Y r) (v r) :=
  Fits.rate (G:=G) (g:=g) (closure_interior_Icc hab.ne).symm.subset
    (by rwa [interior_Icc]) hd hv
#print axioms Fits.rate
#print axioms Fits.closedRate

end ADM.Slice
