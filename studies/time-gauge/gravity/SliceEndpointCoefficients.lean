import SliceEndpointProduct
import SliceEndpointUniform

/-! # The measured recurrence from the local ordered equation -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Endpoint
variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]
variable (m : Mean Ω) (p : Band Ω)


theorem Mean.evaluate {x : ℝ} {f : ℕ → C(Ω,ℝ)} {y : C(Ω,ℝ)}
    (ht : HasSum (fun n => x^n • f n) y) :
    HasSum (fun n => m.avg (f n) * x^n) (m.avg y) := by
  simpa only [map_smul,smul_eq_mul,mul_comm] using m.avg.hasSum ht

theorem Mean.coefficients (hp : p.Positive) (hl : p.Law m.avg) (n : ℕ) :
    ∑ k ∈ Finset.range (n+1), m.avg (p.D k) * m.avg (p.G (n-k)) = m.avg (p.W n) := by
  refine scalars_unique (a:=fun n => ∑ k ∈ Finset.range (n+1),
    m.avg (p.D k)*m.avg (p.G (n-k))) (b:=fun n => m.avg (p.W n)) ?_ n
  filter_upwards [hl,p.uniform hp] with t ht hU
  obtain ⟨X,Y,Z,hx,he⟩ := ht
  obtain ⟨hd,hg,hw⟩ := hU X Y Z hx
  have ht' := coeff_mul (t:=t) (a:=fun k => m.avg (p.D k)) (b:=fun k => m.avg (p.G k))
    (m.evaluate (f:=p.D) hd) (m.evaluate (f:=p.G) hg)
  rw [he] at ht'
  exact ⟨m.avg Z,ht',m.evaluate (f:=p.W) hw⟩

def Band.loss (n : ℕ) : C(Ω,ℝ) :=
  (if n = 0 then p.r else 0) - p.D n

theorem Mean.recurrence (hp : p.Positive) (hl : p.Law m.avg) (n : ℕ) :
    m.avg p.r * m.avg (p.G n) = m.avg (p.W n) +
      ∑ k ∈ Finset.range (n+1), m.avg (p.loss k) * m.avg (p.G (n-k)) := by
  simp only [Band.loss,map_sub,sub_mul,Finset.sum_sub_distrib,m.coefficients p hp hl]
  rw [add_sub_cancel]
  simp [apply_ite]

theorem Mean.relation (n : ℕ) :
    ((n:ℝ)+2)*(n+1) * m.avg (p.loss (n+2)) = m.avg (p.G n) := by
  rw [← smul_eq_mul,← map_smul]
  apply congrArg m.avg
  ext ξ
  simp only [Band.loss,Nat.succ_ne_zero,↓reduceIte,zero_sub,ContinuousMap.smul_apply,
    ContinuousMap.neg_apply,smul_eq_mul,Band.D,Band.G,ContinuousMap.coe_mk,d]
  field_simp
#print axioms Mean.evaluate
#print axioms Mean.coefficients
#print axioms Mean.recurrence
#print axioms Mean.relation

end Endpoint

end ADM.Slice
