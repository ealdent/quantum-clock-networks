import TorusHamiltonGrow

/-! # Exact full-generator force on every omitted TT direction -/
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
open Mix (includeData include_apply up_field)
variable {S T : Finset Site} {s s' c r : ℝ} (u : Chart S s c) (v : Chart T s' c)
  (h : S ⊆ T) {d w : Input S} {N : R} {X : Vec R}

theorem kick_up (hu : Inside s u.t d) (hv : Inside s' v.t (includeData h d)) (U : Tensor R) :
    kick c (u.z d) (u.P d) (u.sym d) N X U =
      kick c (v.z (includeData h d)) (v.P (includeData h d)) (v.sym _) N X U := by
  have hz := (Mix.data_agree u v h hu hv).1
  have hp := Mix.momentum_agrees u v h hu hv
  rw [hz]
  exact (show ∀ {A B : Tensor R} (ha : Sym A) (hb : Sym B), A = B →
      kick c (v.z (includeData h d)) A ha N X U =
        kick c (v.z (includeData h d)) B hb N X U from
      fun ha hb he => by subst he; rfl) _ _ hp

/-- Every larger chart yields the same answer to a fixed omitted-mode
metric test. No shift contributes to this rate once the full metric
equation is met. -/
theorem omitted (hu : Inside s u.t d) (hv : Inside s' v.t (includeData h d))
    (hm : metricRate u d N X = u.tangent d w)
    {x : Coord T} (ho : ∀ y : Coord S, coordPair (Mix.up h y) x = 0) :
    kick c (u.z d) (u.P d) (u.sym d) N X (test (includeData h d) x) =
      w.1 * coordPair (Response.flow v (includeData h d)).2.2 x := by
  rw [kick_up u v h hu hv,actual_force v hv (metric_up u v h hu hv hm)]
  simp only [readingRate,predicted,left,include_apply,transport_up,ho,mul_zero,add_zero,sub_zero]

#print axioms kick_up
#print axioms omitted

end ADM.Quantum.TorusModuli.Hamilton
