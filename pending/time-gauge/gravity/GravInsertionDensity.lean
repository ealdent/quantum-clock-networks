import GravInsertionCoefficient

/-! # A single net of scalar insertions can imitate any linear action on the variance polynomials -/
noncomputable section
namespace ADM.Quantum.HalfFock.Insertion
open TorusSpace Polynomial Variance Moments
open scoped ComplexConjugate Topology InnerProductSpace
open Filter
open Dilation (Weighted WJ)
set_option maxHeartbeats 1280000
set_option synthInstance.maxHeartbeats 248000
set_option synthInstance.maxSize 2380

def columns (S : Finset P) : P →ₗ[ℂ] (S → Weighted) :=
  LinearMap.pi fun p => WJ.comp (poly.comp (LinearMap.mulRight ℂ p.val))

theorem columns_apply (S : Finset P) (c : P) (p : S) :
    columns S c p = WJ (poly (c * p.val)) := rfl

theorem rank_one (S : Finset P) (k : ℕ) (v : Weighted) :
    (fun p : S => (poly p.val).coeff k • v) ∈ (LinearMap.range (columns S)).topologicalClosure := by
  obtain ⟨d,hd⟩ := block S k
  apply (dense_powers d).induction_on
    (p := fun x => (fun p : S => (poly p.val).coeff k • x) ∈
      (LinearMap.range (columns S)).topologicalClosure) v
  · exact (Submodule.isClosed_topologicalClosure _).preimage
      (continuous_pi fun _ => continuous_const.smul continuous_id)
  intro q
  apply Submodule.le_topologicalClosure
  obtain ⟨c,hc⟩ := hd q
  exact ⟨c,funext fun p => by rw [columns_apply,hc p.val p.property,map_smul]⟩

theorem expand (F : ℂ[X] →ₗ[ℂ] Weighted) (q : ℂ[X]) (s : Finset ℕ) (h : q.support ⊆ s) :
    ∑ k ∈ s, q.coeff k • F (X^k) = F q := by
  rw [← Finset.sum_subset (f:=fun k => q.coeff k • F (X^k)) h (fun k _ hk =>
    by simp only [notMem_support_iff.mp hk,zero_smul])]
  exact (show ∑ k ∈ q.support, q.coeff k • F (X^k) =
    F (∑ k ∈ q.support, C (q.coeff k) * X^k) by
      simp only [map_sum,← smul_eq_C_mul,map_smul]).trans (congrArg F
        (as_sum_support_C_mul_X_pow q).symm)

theorem finite_action (S : Finset P) (F : ℂ[X] →ₗ[ℂ] Weighted) :
    (fun p : S => F (poly p.val)) ∈ (LinearMap.range (columns S)).topologicalClosure := by
  let s := S.biUnion fun p => (poly p).support
  have eq : (fun p : S => F (poly p.val)) =
      ∑ k ∈ s, (fun p : S => (poly p.val).coeff k • F (X^k)) := by
    funext p
    rw [Finset.sum_apply,expand F _ s
      (fun _ hk => Finset.mem_biUnion.mpr ⟨p.val,p.property,hk⟩)]
  rw [eq]
  exact Submodule.sum_mem _ fun k _ => rank_one S k _

theorem approximation (S : Finset P) (F : ℂ[X] →ₗ[ℂ] Weighted) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : P, ∀ p ∈ S, dist (WJ (poly (c*p))) (F (poly p)) < ε := by
  have h := finite_action S F
  rw [← SetLike.mem_coe,Submodule.topologicalClosure_coe] at h
  obtain ⟨_,⟨c,rfl⟩,hc⟩ := Metric.mem_closure_iff.mp h ε hε
  rw [dist_comm,dist_pi_lt_iff hε] at hc
  exact ⟨c,fun p hp => hc ⟨p,hp⟩⟩

abbrev Index := Finset P × ℕ

open Classical in
def refining : Filter Index := atTop ×ˢ atTop

open Classical in
instance : refining.NeBot := by unfold refining; infer_instance

theorem arbitrary (F : ℂ[X] →ₗ[ℂ] Weighted) :
    ∃ c : Index → P, ∀ p : P, Tendsto (fun i => WJ (poly (c i * p)))
      refining (𝓝 (F (poly p))) := by
  classical
  choose c hc using (fun i : Index => approximation i.1 F
    (ε:=1/((i.2:ℝ)+1)) (by positivity))
  refine ⟨c,fun p => Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  have ht : Tendsto (fun i : Index => 1/((i.2:ℝ)+1)) refining (𝓝 (0:ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp tendsto_snd
  have hm : ∀ᶠ i : Index in refining, p ∈ i.1 :=
    (tendsto_fst.eventually (eventually_ge_atTop ({p} : Finset P))).mono
      (fun _ h => h (Finset.mem_singleton_self p))
  filter_upwards [ht.eventually (gt_mem_nhds hε),hm] with i e h
  exact (hc i p h).trans e
#print axioms columns_apply
#print axioms rank_one
#print axioms expand
#print axioms finite_action
#print axioms approximation
#print axioms arbitrary
end ADM.Quantum.HalfFock.Insertion
