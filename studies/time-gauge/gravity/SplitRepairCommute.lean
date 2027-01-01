import SplitRepairExact

/-! # Commuting convolution generators at each cutoff -/
noncomputable section
namespace ADM.Split
open SplitLimit SplitWick TorusSpace Finset
open SplitWick.Domain.Spatial (Translation)
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000
open SplitADM
namespace Repeat

variable {n : ℕ} {A : Type} [Ring A] [Algebra ℂ A] {F : Family (Addr n Slot) A}
   (hc : CCR (symp n) F)
include hc

private theorem qq (x y : Cell n) (i j k l : I) :
    act (F.φ (x,(k,l),false)) (F.φ (y,(i,j),false)) = 0 := by
  rw [act_def,Family.ccr,hc]
  simp [symp]

private theorem q_tensor (x y : Cell n) (i j k l : I) :
    act (F.φ (x,(k,l),false)) (tensor F y false i j) = 0 := by
  rw [tensor,map_smul,map_add,qq hc,qq hc,add_zero,smul_zero]

private theorem q_mom (x y : Cell n) (i j k l : I) :
    act (F.φ (x,(k,l),false)) (tensor F y true i j) =
      (1/2:ℂ) • ((if y=x ∧ i=k ∧ j=l then (count n:ℂ) • (1:A) else 0) +
        (if y=x ∧ j=k ∧ i=l then (count n:ℂ) • (1:A) else 0)) := by
  rw [tensor,map_smul,map_add,act_flip (F.φ (x,(k,l),false)),
    act_flip (F.φ (x,(k,l),false)),raw_q hc,raw_q hc]
  split_ifs <;> simp

private theorem push_coord (x y : Cell n) (k l : I) :
    (∑ i, ∑ j, act (F.φ (x,(k,l),false)) (tensor F x true i j *
      tensor F y false i j)) = (count n:ℂ) • tensor F y false k l := by
  simp only [act_mul,q_tensor hc,mul_zero,add_zero,q_mom hc,
    true_and,ite_and,smul_mul_assoc,add_mul,Finset.sum_add_distrib,
    ←Finset.smul_sum,ite_mul,zero_mul,one_mul]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true,Finset.sum_ite_irrel,Finset.sum_const_zero]
  rw [tensor_sym F y false l k]
  module

theorem hop_coordinate_raw (a x : Cell n) (k l : I) :
    act ((hop a).wick F) (F.φ (x,(k,l),false)) = -tensor F (x+a) false k l := by
  rw [act_flip]
  simp only [hop,Block.wick_scale,Block.wick_collect,map_smul,map_sum,pair_action]
  rw [Finset.sum_eq_single_of_mem x (mem_univ _)]
  · rw [push_coord hc,smul_smul,Complex.ofReal_inv,inv_mul_cancel₀
      (Complex.ofReal_ne_zero.mpr (count_pos n).ne'),one_smul]
  intro y _ hy
  simp [act_mul,q_mom hc,q_tensor hc,hy]

theorem hop_coordinate (a x : Cell n) (k l : I) :
    act ((hop a).wick F) (tensor F x false k l) = -tensor F (x+a) false k l := by
  rw [tensor,map_smul,map_add,hop_coordinate_raw hc,hop_coordinate_raw hc,tensor_sym F _ _ l k]
  module

/-- Reindexing the momentum term cancels the coordinate term site by site. -/
theorem hop_commute (a b : Cell n) : act ((hop a).wick F) ((hop b).wick F) = 0 := by
  let f (s t : Cell n) := ∑ i, ∑ j, tensor F s true i j * tensor F t false i j
  have eq : (∑ s, f (s-a) (s+b)) = ∑ s, f s ((s+b)+a) := by
    conv_lhs => rw [←Equiv.sum_comp (Equiv.addRight a) (fun s => f (s-a) (s+b))]
    change (∑ s, f (s+a-a) (s+a+b)) = _
    simp only [add_sub_cancel_right,add_right_comm (_:Cell n) a b]
  generalize he : (hop a).wick F = Z
  simp only [hop,Block.wick_scale,Block.wick_collect,map_smul,map_sum,pair_action,act_mul]
  rw [←he]
  simp only [hop_tensor hc,hop_coordinate hc,mul_neg,←sub_eq_add_neg,Finset.sum_sub_distrib]
  unfold f at eq
  rw [eq,sub_self,smul_zero]

omit hc

theorem transport_commute (a b : Cell n → ℝ) : act (transport a) (transport b) = 0 := by
  have h (x y : Cell n) : act (T x) (T y) = 0 := hop_commute (W.quantum_law n Slot) _ _
  rw [with_transport]
  apply Finset.sum_eq_zero
  intro x _
  rw [act_flip,with_transport]
  simp only [h,smul_zero,sum_const_zero,neg_zero]

end Repeat

theorem W.shiftFix_commute {X Y : Vec R} (hx : Translation X) (hy : Translation Y) (j : ℕ) :
    Repeat.act (action (shiftFix X) j) (action (shiftFix Y) j) = 0 := by
  rw [shiftFix_translation hx,shiftFix_translation hy,Repeat.transport_commute]

#print axioms Repeat.hop_coordinate_raw
#print axioms Repeat.hop_coordinate
#print axioms Repeat.hop_commute
#print axioms Repeat.transport_commute
#print axioms W.shiftFix_commute
end ADM.Split
