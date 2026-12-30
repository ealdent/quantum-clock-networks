import TorusRateForce

/-! # The cutoff jet statement depends only on the germs inside the chart -/
noncomputable section
namespace ADM.Quantum.TorusAtlas
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open LatticeLift LatticeReduced
open LatticeChart (Mat Family Cost Mcost)
open LatticeAtlas (Free)
open TorusLapse (Bounded lapse)
open TorusMetric
open TorusModuli.Hamilton (motion motion_eq)
open EinsteinKinetic (T size scaled_q size_mul size_cancel lie_size T_scale T_scaleR)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000

variable {s c : ℝ} {d : State} {u : Atlas s c} (b : Gauge u)

theorem Jets.transfer {K : Set (State × Point)} {F G : State × Point → ℝ}
    (hf : Jets K spatialCut F) (hd : ∀ y ∈ K, Ball s u.t y.1)
    (he : ∀ y : State × Point, Ball s u.t y.1 → F y = G y) :
    Jets K spatialCut G := by
  have e : ∀ y : State × Point, Ball s u.t y.1 → F =ᶠ[𝓝 y] G := by
    intro y hy
    filter_upwards [continuousAt_fst.tendsto.eventually hy.nhds] with z hz
    exact he z hz
  have ec (S : Finset Site) (y) (hy : y ∈ K) :
      F ∘ spatialCut S =ᶠ[𝓝 y] G ∘ spatialCut S :=
    (e (spatialCut S y) ((hd y hy).truncate S)).comp_tendsto (spatialCut S).continuous.continuousAt
  refine ⟨fun y hy => (hf.analytic y hy).congr (e y (hd _ hy)),?_,?_,?_⟩
  · intro ε h
    filter_upwards [hf.value ε h] with S hS y hy
    rw [← (ec S y hy).eq_of_nhds,← (e y (hd _ hy)).eq_of_nhds]
    exact hS y hy
  · intro ε h
    filter_upwards [hf.first ε h] with S hS y hy
    rw [← (ec S y hy).fderiv_eq,← (e y (hd _ hy)).fderiv_eq]
    exact hS y hy
  · intro n ε h
    filter_upwards [hf.every n ε h] with S hS y hy
    rw [← ((ec S y hy).iteratedFDeriv ℝ n).eq_of_nhds,
      ← ((e y (hd _ hy)).iteratedFDeriv ℝ n).eq_of_nhds]
    exact hS y hy

#print axioms Jets.transfer

end ADM.Quantum.TorusAtlas
