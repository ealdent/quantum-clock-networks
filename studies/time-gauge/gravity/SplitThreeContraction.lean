import SplitThreeTurn

/-! # Vacuum pairing of a metric-momentum Wick product against the DeWitt quadratic -/

noncomputable section
namespace ADM.Split.Three
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM Repeat
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

variable {n : ℕ}

private theorem act_tensor_left (x : Cell n) (i j : I) (Y : End) :
    Repeat.act (tensor (Fock n) x true i j) Y = (1/2:ℂ) •
      (Repeat.act ((Fock n).φ (x,(i,j),true)) Y + Repeat.act ((Fock n).φ (x,(j,i),true)) Y) := by
  rw [act_flip,tensor,map_smul,map_add,act_flip Y _,act_flip Y ((Fock n).φ (x,(j,i),true))]
  module

private theorem act_qp (x y : Cell n) (i j k l : I) :
    Repeat.act (tensor (Fock n) x false i j) (tensor (Fock n) y true k l) =
      if x = y then ((count n:ℂ) * projectC i j k l) • (1:End) else 0 := by
  rw [act_flip,act_tensor_left,flow_q (W.quantum_law n Slot),
    flow_q (W.quantum_law n Slot)]
  by_cases h : x = y
  · subst y
    simp only [true_and,↓reduceIte,projectC,@eq_comm _ k i,@eq_comm _ k j,
      @eq_comm _ l i,@eq_comm _ l j,@and_comm (j = l) (i = k),@and_comm (i = l) (j = k)]
    split_ifs <;> module
  simp [h,Ne.symm h]

theorem act_8p (x y : Cell n) (k l : I) :
    Repeat.act (K8 x) (tensor (Fock n) y true k l) = 0 := by
  rw [act_flip,act_tensor_left,K8]
  simp only [flatBlock,Block.wick_collect,Block.wick_plus,Block.wick_scale,map_sum,map_add,
    map_smul,pair_action,act_mul,flow_p (W.quantum_law n Slot),zero_mul,mul_zero,add_zero,
    smul_zero,Finset.sum_const_zero,neg_zero]

def pairNoise (i j k l : I) :=
  ∑ a, ∑ b, (2 * projectC i j a b * projectC a b k l -
    (1/2:ℂ) * (projectC i j a a * projectC b b k l + projectC i j b b * projectC a a k l))

theorem vac_qp (x y : Cell n) (i j k l : I) :
    vacuum (Repeat.act (K8 x) ((qp y i j k l).wick (Fock n))) =
      if x = y then -((count n:ℂ)^2/2) * pairNoise i j k l else 0 := by
  rw [qp,act_product _ _ (axis_deg _ _ _ _) (axis_deg _ _ _ _),axis_wick,axis_wick,
    act_mul,act_8p,mul_zero,add_zero,act_flip,K8]
  simp only [flatBlock,Block.wick_collect,Block.wick_plus,Block.wick_scale,map_sum,map_add,
    map_smul,pair_action,act_mul,act_qp]
  by_cases h : x = y
  · subst y
    have e (X Y : End) : vacuum ((-X) * Y) = -vacuum (X*Y) := by
      rw [←neg_one_smul ℂ,smul_mul_assoc,map_smul,neg_one_smul]
    rw [e,if_pos rfl,neg_mul,neg_inj]
    simp only [↓reduceIte,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,
      Finset.sum_mul,add_mul,map_sum,map_add,map_smul,vac_pp,smul_eq_mul,
      pairNoise,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    push_cast
    ring
  simp [h,Ne.symm h]

private theorem turn_noise :
    -6 * pairNoise 0 0 0 0 +
    (-5) * pairNoise 1 1 0 0 + pairNoise 1 1 1 1 - pairNoise 1 1 2 2 +
    (-5) * pairNoise 2 2 0 0 - pairNoise 2 2 1 1 + pairNoise 2 2 2 2 +
    4 * pairNoise 1 2 1 2 = 12 := by
  simp +decide [pairNoise,projectC,Fin.sum_univ_three]
  norm_num

theorem vac_turn (x y : Cell n) :
    vacuum (Repeat.act (K8 x) ((turnBlock y).wick (Fock n))) =
      if x = y then -6 * (count n:ℂ)^2 else 0 := by
  simp only [turnBlock,Block.wick_plus,Block.wick_scale,map_add,map_smul,vac_qp,smul_eq_mul]
  by_cases h : x = y
  · simp only [h,↓reduceIte]
    push_cast
    linear_combination -((count n:ℂ)^2/2) * turn_noise
  simp [h]

theorem local_87t (x y z : Cell n) :
    vacuum (Repeat.act (K8 x) (Repeat.act (K7 y) (trans z))) =
      if x = y ∧ y = z then 6 * (count n:ℂ)^3 else 0 := by
  rw [act_7t,map_neg,map_smul,map_neg,map_smul,smul_eq_mul,vac_turn]
  by_cases k : y = z
  · subst z
    by_cases h : x = y <;> simp [h]
    ring
  simp [k]

#print axioms act_8p
#print axioms pairNoise
#print axioms vac_qp
#print axioms vac_turn
#print axioms local_87t

end ADM.Split.Three
