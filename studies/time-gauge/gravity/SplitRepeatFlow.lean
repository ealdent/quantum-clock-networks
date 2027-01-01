import SplitRepeatHop

/-! # The exact translation action on lattice momenta -/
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

variable {A : Type} [Ring A] [Algebra ℂ A] {F : Family (Addr n Slot) A}
    (hc : CCR (symp n) F)
include hc

theorem hop_raw (a x : Cell n) (k l : I) :
    act ((hop a).wick F) (F.φ (x,(k,l),true)) = tensor F (x-a) true k l := by
  rw [act_flip]
  simp only [hop,Block.wick_scale,Block.wick_collect,map_smul,map_sum,pair_action]
  rw [Finset.sum_eq_single (x-a)]
  · rw [sub_add_cancel,pull hc,smul_smul,Complex.ofReal_inv, mul_neg,inv_mul_cancel₀
      (Complex.ofReal_ne_zero.mpr (count_pos n).ne'),neg_one_smul,neg_neg]
  · intro y _ hy
    have hxy : x ≠ y + a := by
      intro he
      exact hy ((sub_eq_iff_eq_add.mpr he).symm)
    simp [act_mul,flow_p hc,flow_q hc,hxy]
  simp

theorem hop_tensor (a x : Cell n) (k l : I) :
    act ((hop a).wick F) (tensor F x true k l) = tensor F (x-a) true k l := by
  rw [tensor,map_smul,map_add,hop_raw hc,hop_raw hc,tensor_sym F _ _ l k]
  module

omit hc

/-- Superposition of displacements indexed by the separation vector. -/
def kernel (a : Cell n → ℝ) : Chart n Slot :=
  Block.collect univ fun y => (hop y).scale (a y)

theorem kernel_tensor (hc : CCR (symp n) F) (a : Cell n → ℝ) (x : Cell n) (k l : I) :
    act ((kernel a).wick F) (tensor F x true k l) =
      ∑ y, (a y : ℂ) • tensor F (x-y) true k l := by
  rw [act_flip,kernel,Block.wick_collect,map_sum,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro y _
  rw [Block.wick_scale,map_smul,act_flip _ ((hop y).wick F),hop_tensor hc,smul_neg,neg_neg]

#print axioms hop_raw
#print axioms hop_tensor
#print axioms kernel_tensor

end ADM.Split.Repeat
