import TensorFormPositive

/-! # The response as a symmetric bilinear form on the tensor quotient -/
noncomputable section
namespace ADM.Quantum.TensorForm
open TorusSpace Wheeler LatticeTT HJ.Sample Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

variable {z : ℂ}

theorem add_left (hz : 0 ≤ z.re) (u v w : Fields J) :
    response z (u+v) w = response z u w + response z v w := by
  rw [response,response,response,← (convergent u w hz).tsum_add (convergent v w hz)]
  refine tsum_congr fun i => ?_
  rw [entry,entry,entry,map_add,add_mul,Complex.ofReal_add,mul_add]

theorem mul_left (z : ℂ) (r : ℝ) (v w : Fields J) :
    response z (r • v) w = r • response z v w := by
  rw [response,response,Complex.real_smul,← tsum_mul_left]
  refine tsum_congr fun i => ?_
  rw [entry,entry,map_smul,smul_eq_mul,mul_assoc,Complex.ofReal_mul,
    mul_left_comm]

def form (hz : 0 ≤ z.re) : Fields J →ₗ[ℝ] Fields J →ₗ[ℝ] ℂ :=
  LinearMap.mk₂ ℝ (response z) (add_left hz) (mul_left z)
    (fun u v w => by rw [symmetric_response,add_left hz,symmetric_response v,
      symmetric_response w])
    (fun r u v => by rw [symmetric_response,mul_left,symmetric_response v])

def null : Submodule ℝ (Fields J) := ⨅ i, LinearMap.ker (amplitude i)

theorem mem_null (v : Fields J) : v ∈ null ↔ Invisible v := by
  simp only [null,Submodule.mem_iInf,LinearMap.mem_ker,Invisible]

abbrev Data := Fields J ⧸ null

def descend (hz : 0 ≤ z.re) : Data →ₗ[ℝ] Data →ₗ[ℝ] ℂ :=
  null.liftQ
    { toFun := fun v => null.liftQ (form hz v) (by
        intro w hw
        exact LinearMap.mem_ker.mpr ((symmetric_response v w z).trans
          (zero_of_invisible w v z ((mem_null w).mp hw))))
      map_add' := by
        intro u v
        apply LinearMap.ext
        intro q
        refine Quotient.inductionOn' q fun w => ?_
        exact add_left hz u v w
      map_smul' := by
        intro r v
        apply LinearMap.ext
        intro q
        refine Quotient.inductionOn' q fun w => ?_
        exact mul_left z r v w }
    (by
      intro v hv
      apply LinearMap.mem_ker.mpr
      apply LinearMap.ext
      intro q
      refine Quotient.inductionOn' q fun w => ?_
      exact zero_of_invisible v w z ((mem_null v).mp hv))

theorem descend_value (hz : 0 ≤ z.re) (v w : Fields J) :
    descend hz (null.mkQ v) (null.mkQ w) = response z v w := rfl

theorem quotient_positive (hz : 0 ≤ z.re) {q : Data} (hq : q ≠ 0) :
    0 < (descend hz q q).re := by
  obtain ⟨v,rfl⟩ := null.mkQ_surjective q
  rw [descend_value,definite v hz]
  exact fun e => hq ((Submodule.Quotient.mk_eq_zero _).mpr ((mem_null v).mpr e))

#print axioms form
#print axioms descend_value
#print axioms quotient_positive

end ADM.Quantum.TensorForm
