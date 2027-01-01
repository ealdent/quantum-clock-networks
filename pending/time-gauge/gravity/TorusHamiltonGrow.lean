import TorusHamiltonTest
import TorusMixCompatibility

/-! # Ambient metric tests and the action of translations under zero extension -/
noncomputable section
namespace ADM.Quantum.TorusModuli.Hamilton
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open LatticeLift LatticeReduced
open EinsteinKinetic (MatJet)
open LatticeShear (generator)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000


open Response (metricRate)
open Mix (up includeData up_field include_apply)
open LatticeChart (embedCoord rotationVelocity embedCoord_at embedCoord_outside)
variable {S T : Finset Site} {s s' c : ℝ} (u : Chart S s c) (v : Chart T s' c)
  (h : S ⊆ T) {d w : Input S} {N : R} {X : Vec R}

theorem axis_up (j : I) (x : Coord S) : axis j (Mix.up h x) = Mix.up h (axis j x) := by
  refine Prod.ext rfl ?_
  change rotationVelocity j (embedCoord h x.2) = embedCoord h (rotationVelocity j x.2)
  funext i b
  by_cases hi : i.val ∈ S
  · let a : ↥S := ⟨i.val,hi⟩
    have e (z : LatticeChart.Coord S) (b : Fin 2) : embedCoord h z i b = z a b :=
      embedCoord_at h z a b
    rw [e]
    simp only [rotationVelocity,e]
    rfl
  · rw [embedCoord_outside h _ i hi]
    simp [rotationVelocity,embedCoord_outside h _ i hi]

theorem transport_up (X : Vec R) (x : Coord S) :
    transport X (Mix.up h x) = Mix.up h (transport X x) := by
  simp only [transport,axis_up,map_sum,map_smul]

theorem metric_up (hu : Inside s u.t d) (hv : Inside s' v.t (includeData h d))
    (hm : metricRate u d N X = u.tangent d w) :
    metricRate v (includeData h d) N X = v.tangent (includeData h d) (includeData h w) := by
  obtain ⟨hz,hW⟩ := Mix.data_agree u v h hu hv
  rw [metricRate,← hz,← hW,← metricRate,hm,Chart.tangent,Chart.tangent,Chart.q,Chart.q,
    ← hz,include_apply h w,up_field]
  rfl

#print axioms transport_up
#print axioms metric_up

end ADM.Quantum.TorusModuli.Hamilton
