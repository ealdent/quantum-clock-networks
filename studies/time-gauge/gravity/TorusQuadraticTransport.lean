import TorusQuadraticHybrid

/-! # A strongly continuous physical oscillator transport on bounded operations. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open LatticeCharge (Site)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick.Infinite (AllMode neutral End Space)
open TorusUnitary (Path)
open TorusUnitary (Limit)
open AntiWick.Infinite (AllOcc)
open AntiWick.Infinite.Occupation (ParticleCap)
variable {a s c : ℝ} {u : Atlas s c}

variable (s c : ℝ) (A : Finset Site)

theorem continuous_motion {T : Type} [TopologicalSpace T] {p q : T → ℝ} (hp : Continuous p)
    (hq : Continuous q) {f : T → ↥neutral} (hf : Continuous f) :
    Continuous (fun z => physicalU s c A (p z) (q z) (f z)) := by
  refine continuous_iff_continuousAt.mpr fun z => Metric.tendsto_nhds.mpr fun ε he => ?_
  have h : Continuous (fun y => physicalU s c A (p y) (q y) (f z)) :=
    (physicalU_joint s c A (f z)).comp (hp.prodMk hq)
  filter_upwards [Metric.tendsto_nhds.mp (hf.tendsto z) _ (half_pos he),
    Metric.tendsto_nhds.mp (h.tendsto z) _ (half_pos he)] with y hy hz
  refine (dist_triangle _ (physicalU s c A (p y) (q y) (f z)) _).trans_lt ?_
  rw [(physicalU s c A (p y) (q y)).isometry.dist_eq]
  exact (add_lt_add hy hz).trans_eq (add_halves _)

def transport (p q : ℝ) (P : End) : End :=
  (physicalU s c A q p).toContinuousLinearEquiv.toContinuousLinearMap *
    P * (physicalU s c A p q).toContinuousLinearEquiv.toContinuousLinearMap

theorem transport_apply (p q : ℝ) (P : End) (x : ↥neutral) :
    transport s c A p q P x = physicalU s c A q p (P (physicalU s c A p q x)) := rfl

theorem transport_pull (p q : ℝ) (P : End) (x : ↥neutral) :
    transport s c A p q P x = pull (physicalU s c A p) P q q x := rfl

theorem transport_continuous {T : Type} [TopologicalSpace T] {p q : T → ℝ} (hp : Continuous p)
    (hq : Continuous q) {f : T → ↥neutral} (hf : Continuous f) (P : End) :
    Continuous (fun z => transport s c A (p z) (q z) P (f z)) :=
  continuous_motion s c A hq hp (P.continuous.comp (continuous_motion s c A hp hq hf))

theorem transport_image (a : ℝ) (P : End) {K : Set ↥neutral} (hK : IsCompact K) :
    IsCompact ((fun p : ℝ × ↥neutral => transport s c A 0 p.1 P p.2) ''
      (Icc (-a) a ×ˢ K)) :=
  (isCompact_Icc.prod hK).image
    (transport_continuous s c A continuous_const continuous_fst continuous_snd P)
#print axioms continuous_motion
#print axioms transport_apply
#print axioms transport_pull
#print axioms transport_continuous
#print axioms transport_image

end ADM.Quantum.Osgood.Quadratic
