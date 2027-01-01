import GravJointRateChern

/-! # Descent of the actual corrected metric operator and scalar detector -/

noncomputable section
namespace ADM.Quantum.GravJoint.Rate
open MeasureTheory Set Filter Polynomial
open HalfFock.Dilation (Weighted μ WJ WJ_ae evolution evolution_ae factor corrected)
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2160

open GravStationary (Test lift lift_induction physical conjugate conjugate_at physical_lift
  real_ext at_monomial universal universal_eval)
open HalfFock.Dilation (physicalCore physicalGraph physical_generator physical_selfadjoint)
open Stationary (Critical)
open ProfileScale (coefficient)
variable (u : Interaction) (r : Critical u)


theorem conjugate_descends {p q : Test u} (h : packet u r p = packet u r q) :
    packet u r (conjugate u r p) = packet u r (conjugate u r q) := by
  apply graph_unique u r (graph_packet u r p)
  rw [h]
  exact graph_packet u r q

theorem conjugate_preserves {p : Test u} (h : p ∈ GravStationary.constraints u r) :
    conjugate u r p ∈ GravStationary.constraints u r := by
  rw [← packet_kernel,LinearMap.mem_ker] at h ⊢
  simpa only [map_zero] using conjugate_descends u r (q:=0) (h.trans (map_zero _).symm)

theorem graph_domain_dense :
    Dense {x : Space | ∃ y, (x,y) ∈ graph u r} := by
  intro x
  apply closure_mono _ (packet_dense u r x)
  rintro _ ⟨p,rfl⟩
  exact ⟨_,graph_packet u r p⟩

/-- Multiplication by the variance on the maximal L² domain. -/
def varianceGraph (v w : Space) : Prop := ∀ᵐ t ∂μ, w t = (t:ℂ) • v t

theorem varianceGraph_packet (p : Test u) :
    varianceGraph (packet u r p) (packet u r (GravStationary.detector u r p)) := by
  filter_upwards [packet_eval u r p,packet_eval u r (GravStationary.detector u r p)] with t e h
  apply Lp.ext
  filter_upwards [e,h,Lp.coeFn_smul (t:ℂ) (packet u r p t)] with z a b k
  rw [k,Pi.smul_apply,b,a,GravStationary.detector_fixed,eval_mul,eval_X,smul_eq_mul]

theorem varianceGraph_scale (s : ℝ) {v w : Space} (h : varianceGraph v w) :
    varianceGraph (scale s v) ((Real.exp (-s):ℂ) • scale s w) := by
  filter_upwards [scale_ae s v,scale_ae s w,scaled_ae s h,
    Lp.coeFn_smul (Real.exp (-s):ℂ) (scale s w)] with t a b c d
  rw [d,Pi.smul_apply,a,b,c,Complex.ofReal_mul,smul_comm (factor s t:ℂ),
    smul_smul,← mul_assoc,← Complex.ofReal_mul,← Real.exp_add,neg_add_cancel,Real.exp_zero,
    Complex.ofReal_one,one_mul]

theorem varianceGraph_evolve (s : ℝ) (v w : Space) :
    varianceGraph (evolve s v) ((Real.exp (-((3/2)*s)):ℂ) • evolve s w) ↔
      varianceGraph v w := by
  refine ⟨fun h => ?_,varianceGraph_scale _⟩
  have e := varianceGraph_scale (-((3/2)*s)) h
  simpa only [evolve,map_smul,scale_add,neg_add_cancel,scale_zero,neg_neg,smul_smul,
    ← Complex.ofReal_mul,← Real.exp_add,add_neg_cancel,Real.exp_zero,Complex.ofReal_one,
    one_smul] using e

#print axioms conjugate_descends
#print axioms conjugate_preserves
#print axioms graph_domain_dense
#print axioms varianceGraph_packet
#print axioms varianceGraph_evolve
end ADM.Quantum.GravJoint.Rate
