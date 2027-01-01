import SliceDirectClock
import SliceConfidenceMeter

/-! # Translation of a fixed event and its Born weight on the simultaneous solution quotient -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Confidence
open Hardy Shift Cell Resolve MeasureTheory Direct
variable {ι : Type} [MeasurableSpace ι] [MeasurableSingletonClass ι] {tag : ℝ → ι}
  (hm : Measurable tag) (S : Finset X) (D : Bundle) (h : ℝ) (R : Surface)
include hm

omit [MeasurableSingletonClass ι] in
theorem later (t : ℝ) : Measurable (fun η => tag (η+t)) :=
  hm.comp (measurable_id.add_const t)

theorem event_shift (s : Finset ι) (t : ℝ) (ψ : H) :
    U t (event (later hm t) s ψ) = event hm s (U t ψ) := by
  apply Lp.ext
  have hp := (measurePreserving_sub_right volume t).quasiMeasurePreserving
  filter_upwards [U_ae t (event (later hm t) s ψ),hp.ae (event_ae (later hm t) s ψ),
    event_ae hm s (U t ψ),U_ae t ψ] with η hu hs he hψ
  rw [hu,hs,he]
  by_cases hd : tag η ∈ s <;> simp [hd,hψ]

theorem event_weight (s : Finset ι) (t : ℝ) (z : Sector D S h R) :
    weight D S h R z ((event_dirac (later hm t) s D S).onPhysical h R) =
      ‖event hm s (U t (Direct.physical D S h R z))‖^2 := by
  rw [weight,Observable.physical_action,event_pairing,← event_shift,(U t).norm_map]

#print axioms later
#print axioms event_shift
#print axioms event_weight

end Confidence

end ADM.Slice
