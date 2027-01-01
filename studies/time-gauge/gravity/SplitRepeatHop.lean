import SplitRepeatReduction

/-! # Adjoint action of a quadratic translation term -/
noncomputable section
namespace ADM.Split.Repeat
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM
open SplitWick.Wave.Cube (scale frame Frequency side)
variable {n : ℕ}

/-- One term of a translation invariant finite difference stencil. -/
def hop (a : Cell n) : Chart n Slot :=
  (Block.collect univ fun s : Cell n => Block.collect univ fun i : I =>
    Block.collect univ fun j : I =>
      (axisBlock s true i j).prod (axisBlock (s+a) false i j)).scale (count n)⁻¹

variable {A : Type} [Ring A] [Algebra ℂ A] {F : Family (Addr n Slot) A}
    (hc : CCR (symp n) F)
include hc

theorem raw_p (x y : Cell n) (i j k l : I) :
    act (F.φ (x,(k,l),true)) (F.φ (y,(i,j),true)) = 0 := by
  rw [act_def,Family.ccr,hc]
  simp [symp]

theorem raw_q (x y : Cell n) (i j k l : I) :
    act (F.φ (x,(k,l),true)) (F.φ (y,(i,j),false)) =
      if x = y ∧ k = i ∧ l = j then -(count n:ℂ) • (1:A) else 0 := by
  rw [act_def,Family.ccr,hc,smul_smul]
  simp only [symp,Prod.mk.injEq, Bool.true_eq_false, ↓reduceIte]
  split
  · push_cast
    rw [mul_neg,neg_mul_neg,←mul_assoc,Complex.I_mul_I,neg_one_mul]
  simp

theorem flow_p (x y : Cell n) (i j k l : I) :
    act (F.φ (x,(k,l),true)) (tensor F y true i j) = 0 := by
  rw [tensor,map_smul,map_add,raw_p hc,raw_p hc,add_zero,smul_zero]

theorem flow_q (x y : Cell n) (i j k l : I) :
    act (F.φ (x,(k,l),true)) (tensor F y false i j) =
      (1/2:ℂ) • ((if x = y ∧ k = i ∧ l = j then -(count n:ℂ) • (1:A) else 0) +
        (if x = y ∧ k = j ∧ l = i then -(count n:ℂ) • (1:A) else 0)) := by
  rw [tensor,map_smul,map_add,raw_q hc,raw_q hc]

omit hc in
theorem tensor_sym (F : Family (Addr n Slot) A) (s : Cell n) (b : Bool) (i j : I) :
    tensor F s b i j = tensor F s b j i := by rw [tensor,tensor,add_comm]

theorem pull (x y : Cell n) (k l : I) :
    (∑ i, ∑ j, act (F.φ (x,(k,l),true)) (tensor F (y : Cell n) true i j *
      tensor F x false i j)) = -(count n:ℂ) • tensor F y true k l := by
  simp only [act_mul,flow_p hc,zero_mul,zero_add,flow_q hc,
    true_and,ite_and,mul_smul_comm,mul_add,Finset.sum_add_distrib,
    ←Finset.smul_sum,mul_ite,mul_zero,mul_one]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true,Finset.sum_ite_irrel,Finset.sum_const_zero]
  rw [tensor_sym F y true l k]
  module

#print axioms raw_p
#print axioms raw_q
#print axioms flow_p
#print axioms flow_q
#print axioms tensor_sym
#print axioms pull

end ADM.Split.Repeat
