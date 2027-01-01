import GravInsertionWeak

/-! # Weak limits respect the graph of any fixed polynomial multiplier -/
noncomputable section
namespace ADM.Quantum.GravJoint.Local
open MeasureTheory Filter Polynomial GravStationary GravStationary.Local
open HalfFock.Dilation (Weighted μ WJ WJ_ae WJ_inj WJ_dense)
open scoped Topology InnerProductSpace ComplexConjugate
open Stationary (Critical)
open Weight
open HalfFock (P)
open HalfFock.Variance (poly moment)
open HalfFock.Insertion (cost probeSum probeSum_poly diagonal diagonal_nonneg)
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2480

variable {ι : Type*} {l : Filter ι} [l.NeBot]
  {u : Interaction} {r : Critical u} {c : ι → Test u} {V : Bivariate → Space}

def graphColumns (p : Bivariate) : Bivariate →ₗ[ℂ] Pair :=
  pairMap.symm.toLinearMap.comp (J.prod (J.comp (LinearMap.mulRight ℂ p)))

theorem graphColumns_apply (p q : Bivariate) :
    pairMap (graphColumns p q) = (J q, J (q * p)) :=
  pairMap.apply_symm_apply _

theorem Weak.product {f : ι → Bivariate} {p : Bivariate} {x y : Space}
    (ha : Weak l (fun i => J (f i)) x)
    (hb : Weak l (fun i => J (f i * p)) y) :
    ∀ᵐ t : ℝ ∂μ, ∀ᵐ w : ℝ ∂μ, y t w = x t w * (p.eval (C (w:ℂ))).eval (t:ℂ) := by
  have h : pairMap.symm (x,y) ∈ (LinearMap.range (graphColumns p)).topologicalClosure := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure,Submodule.mem_orthogonal']
    intro v hv
    have e (i : ι) : ⟪J (f i),v.ofLp.1⟫_ℂ + ⟪J (f i * p),v.ofLp.2⟫_ℂ = 0 := by
      have k := (Submodule.mem_orthogonal _ _).mp hv _
        (LinearMap.mem_range_self (graphColumns p) (f i))
      rw [WithLp.prod_inner_apply] at k
      change ⟪(pairMap (graphColumns p (f i))).1,v.ofLp.1⟫_ℂ +
        ⟪(pairMap (graphColumns p (f i))).2,v.ofLp.2⟫_ℂ = 0 at k
      rw [graphColumns_apply] at k
      exact k
    exact tendsto_nhds_unique ((ha v.ofLp.1).add (hb v.ofLp.2))
      (tendsto_const_nhds.congr (fun i => (e i).symm))
  rw [← SetLike.mem_coe,Submodule.topologicalClosure_coe] at h
  obtain ⟨a,hA,ht⟩ := mem_closure_iff_seq_limit.mp h
  choose q eq using (show ∀ n, ∃ b, graphColumns p b = a n from hA)
  have t := (pairMap.continuous.tendsto _).comp ht
  rw [pairMap.apply_symm_apply] at t
  have eq' : pairMap ∘ a = fun n => (J (q n), J (q n * p)) := by
    funext n
    rw [Function.comp_apply,← eq n,graphColumns_apply]
  rw [eq'] at t
  exact product_closed p (f:=q) ((continuous_fst.tendsto _).comp t)
    ((continuous_snd.tendsto _).comp t)

theorem times_theta (u : Interaction) (r : Critical u) (b p : Test u) :
    universal u r (multiply u b (theta u p)) = universal u r (multiply u b p) * X := by
  apply real_ext
  intro w
  rw [eval_mul,eval_X,universal_eval,universal_eval,physical_at,physical_at]
  change poly (surface u r w (OrderTest.times b (theta u p))) =
    poly (surface u r w (OrderTest.times b p)) * _
  rw [surface_mul,surface_theta,mul_smul_comm,map_smul,surface_mul,mul_comm _ (C (w:ℂ)),C_mul']

theorem Incoming.theta (h : Incoming u r l c V) (p : Bivariate) :
    ∀ᵐ t ∂μ, ∀ᵐ w : ℝ ∂μ, V (X*p) t w = V p t w * w := by
  obtain ⟨b,rfl⟩ := universal_surj u r p
  have k := h (GravStationary.theta u b)
  simp only [packet_apply,times_theta,universal_theta] at k
  have j := Weak.product (f:=fun i => universal u r (multiply u (c i) b)) (p:=X) (h b) k
  simpa only [eval_X,eval_C] using j
#print axioms graphColumns_apply
#print axioms Weak.product
#print axioms times_theta
#print axioms Incoming.theta
end ADM.Quantum.GravJoint.Local
