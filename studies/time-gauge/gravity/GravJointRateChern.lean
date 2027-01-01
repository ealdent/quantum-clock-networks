import GravJointRateEvents
import GravJointRateAdjoint

/-! # Conservation of the Chern label, its unbounded multiplier and sharp events -/

noncomputable section
namespace ADM.Quantum.GravJoint.Rate
open MeasureTheory Set Filter Polynomial
open HalfFock.Dilation (Weighted μ WJ WJ_ae evolution evolution_ae factor corrected)
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2160

open Cone.KG.Observe.Measurement (project project_inner project_all restrict_ae restrict_norm)
variable {S T : Set ℝ}

/-- The maximal multiplication graph, with the inner L² coordinate
understood only up to its own null sets. -/
def thetaGraph (v w : Space) : Prop :=
  ∀ᵐ t ∂μ, ∀ᵐ z ∂μ, w t z = (z:ℂ) * v t z

theorem thetaGraph_unique {v w w' : Space} (h : thetaGraph v w) (k : thetaGraph v w') :
    w = w' := by
  apply Lp.ext
  filter_upwards [h,k] with t a b
  apply Lp.ext
  filter_upwards [a,b] with z c d
  rw [c,d]

theorem thetaGraph_packet (u : Interaction) (r : Stationary.Critical u)
    (p : GravStationary.Test u) :
    thetaGraph (packet u r p) (packet u r (GravStationary.theta u p)) := by
  filter_upwards [packet_eval u r p,packet_eval u r (GravStationary.theta u p)] with t h k
  filter_upwards [h,k] with z a b
  rw [b,a,GravStationary.physical_theta,eval_smul,smul_eq_mul]

theorem thetaGraph_scale (s : ℝ) {v w : Space} (h : thetaGraph v w) :
    thetaGraph (scale s v) (scale s w) := by
  filter_upwards [scale_ae s v,scale_ae s w,scaled_ae s h] with t a b c
  rw [a,b]
  filter_upwards [Lp.coeFn_smul (factor s t:ℂ) (v (Real.exp s * t)),
    Lp.coeFn_smul (factor s t:ℂ) (w (Real.exp s * t)),c] with z d e f
  rw [d,e,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,f,mul_left_comm]

theorem thetaGraph_evolve (s : ℝ) (v w : Space) :
    thetaGraph (evolve s v) (evolve s w) ↔ thetaGraph v w := by
  refine ⟨fun h => ?_,thetaGraph_scale _⟩
  have e := thetaGraph_scale (-((3/2)*s)) h
  simpa only [evolve,scale_add,neg_add_cancel,scale_zero] using e

def thetaEvent (hs : MeasurableSet S) : Space →L[ℂ] Space := (project μ hs).compLpL 2 μ

theorem thetaEvent_ae (hs : MeasurableSet S) (v : Space) :
    ⇑(thetaEvent hs v) =ᵐ[μ] fun t => project μ hs (v t) := (project μ hs).coeFn_compLpL v

theorem thetaEvent_eval (hs : MeasurableSet S) (v : Space) :
    ∀ᵐ t ∂μ, ⇑(thetaEvent hs v t) =ᵐ[μ] S.indicator ⇑(v t) := by
  filter_upwards [thetaEvent_ae hs v] with t e
  rw [e]
  exact restrict_ae hs (v t)

theorem thetaEvent_univ (v : Space) : thetaEvent MeasurableSet.univ v = v := by
  apply Lp.ext
  filter_upwards [thetaEvent_ae MeasurableSet.univ v] with t e
  rw [e,project_all]

theorem thetaEvent_inter (hs : MeasurableSet S) (ht : MeasurableSet T) (v : Space) :
    thetaEvent hs (thetaEvent ht v) = thetaEvent (hs.inter ht) v := by
  apply Lp.ext
  filter_upwards [thetaEvent_eval hs (thetaEvent ht v),thetaEvent_eval ht v,
    thetaEvent_eval (hs.inter ht) v] with t a b c
  apply Lp.ext
  filter_upwards [a,b,c] with z e k d
  by_cases hx : z ∈ S <;> by_cases hy : z ∈ T <;> simp [e,k,d,hx,hy]

theorem thetaEvent_selfAdjoint (hs : MeasurableSet S) : IsSelfAdjoint (thetaEvent hs) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro v w
  simp only [ContinuousLinearMap.coe_coe,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [thetaEvent_eval hs v,thetaEvent_eval hs w] with t a b
  apply integral_congr_ae
  filter_upwards [a,b] with z e k
  by_cases hz : z ∈ S <;> simp [e,k,hz]

theorem thetaEvent_evolve (s : ℝ) (hs : MeasurableSet S) (v : Space) :
    thetaEvent hs (evolve s v) = evolve s (thetaEvent hs v) :=
  (scale_inner _ (project μ hs) v).symm

theorem event_commute (hs : MeasurableSet S) (ht : MeasurableSet T) (v : Space) :
    logEvent hs (thetaEvent ht v) = thetaEvent ht (logEvent hs v) := by
  apply Lp.ext
  filter_upwards [logEvent_ae hs (thetaEvent ht v),thetaEvent_ae ht (logEvent hs v),
    logEvent_ae hs v,thetaEvent_ae ht v] with t a b c d
  by_cases ht : Real.log t ∈ S <;> simp [a,b,c,d,ht]

theorem thetaEvent_generator (u : Interaction) (r : Stationary.Critical u)
    (hs : MeasurableSet S) {v w : Space} (h : (v,w) ∈ graph u r) :
    (thetaEvent hs v,thetaEvent hs w) ∈ graph u r := by
  apply (generator_iff u r _ _).mpr
  have k := ((thetaEvent hs).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
    0 (graph_derivative u r h)
  change HasDerivAt (fun t => thetaEvent hs (evolve t v)) (thetaEvent hs (Complex.I • w)) 0 at k
  simpa only [thetaEvent_evolve,map_smul] using k

#print axioms thetaGraph_packet
#print axioms thetaGraph_evolve
#print axioms thetaEvent_inter
#print axioms thetaEvent_selfAdjoint
#print axioms thetaEvent_evolve
#print axioms event_commute
#print axioms thetaEvent_generator
end ADM.Quantum.GravJoint.Rate
