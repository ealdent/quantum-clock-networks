import SliceWaveSharpLadders

/-! # Canonical relations and finite-sum norm estimates -/
noncomputable section
namespace ADM.Slice.WaveSharp
open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate InnerProductSpace
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 1000000

open Quantum.AntiWick (Fock basis basis_left)
namespace Particles

theorem l_r (k : Momentum) : lower k * raise k = raise k * lower k + 1 := by
  apply LinearMap.ext
  intro x
  refine val_ext fun μ => ?_
  rw [Module.End.mul_apply,LinearMap.add_apply,Module.End.mul_apply,Module.End.one_apply,
    map_add,lp.coeFn_add,Pi.add_apply,lower_apply,raise_apply,raise_apply,lower_apply,
    Multiset.count_cons_self,Multiset.erase_cons_head,← mul_assoc,amp_sq,Nat.cast_add,
    Nat.cast_one]
  by_cases hm : k ∈ μ
  · rw [Multiset.cons_erase hm,Multiset.count_erase_self,Nat.sub_add_cancel
      (Multiset.count_pos.mpr hm),← mul_assoc _ _ (j x μ),amp_sq]
    ring
  · rw [Multiset.count_eq_zero_of_notMem hm,amp_zero,zero_mul,Nat.cast_zero,zero_add,one_mul,zero_add]

theorem l_r_ne {k l : Momentum} (h : k ≠ l) : lower k * raise l = raise l * lower k := by
  apply LinearMap.ext
  intro x
  refine val_ext fun μ => ?_
  rw [Module.End.mul_apply,Module.End.mul_apply,lower_apply,raise_apply,raise_apply,lower_apply,
    Multiset.count_cons_of_ne (Ne.symm h),Multiset.count_erase_of_ne h,Multiset.erase_cons_tail _ h,
    mul_left_comm]

theorem l_l (k l : Momentum) : lower k * lower l = lower l * lower k := by
  by_cases h : k = l
  · rw [h]
  apply LinearMap.ext
  intro x
  refine val_ext fun μ => ?_
  rw [Module.End.mul_apply,Module.End.mul_apply,lower_apply,lower_apply,lower_apply,lower_apply,
    Multiset.count_cons_of_ne (Ne.symm h),Multiset.count_cons_of_ne h,Multiset.cons_swap,mul_left_comm]

theorem r_r (k l : Momentum) : raise k * raise l = raise l * raise k := by
  by_cases h : k = l
  · rw [h]
  apply LinearMap.ext
  intro x
  refine val_ext fun μ => ?_
  rw [Module.End.mul_apply,Module.End.mul_apply,raise_apply,raise_apply,raise_apply,raise_apply,
    Multiset.count_erase_of_ne (Ne.symm h),Multiset.count_erase_of_ne h,Multiset.erase_comm,mul_left_comm]

def birth (s : Finset Momentum) (a : Momentum → ℂ) : Op := ∑ k ∈ s, a k • raise k

def death (s : Finset Momentum) (a : Momentum → ℂ) : Op := ∑ k ∈ s, conj (a k) • lower k

def trunc (s : Finset Momentum) (a : Momentum → ℂ) : Op := birth s a + death s a

theorem adj (s : Finset Momentum) (a : Momentum → ℂ) (x y : D) :
    ⟪j (birth s a x),j y⟫_ℂ = ⟪j x,j (death s a y)⟫_ℂ := by
  simp only [birth,death,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,
    sum_inner,inner_sum,inner_smul_left,inner_smul_right,adjoint]

theorem adj' (s : Finset Momentum) (a : Momentum → ℂ) (x y : D) :
    ⟪j (death s a x),j y⟫_ℂ = ⟪j x,j (birth s a y)⟫_ℂ := by
  rw [← inner_conj_symm,← adj,inner_conj_symm]

theorem sym (s : Finset Momentum) (a : Momentum → ℂ) (x y : D) :
    ⟪j (trunc s a x),j y⟫_ℂ = ⟪j x,j (trunc s a y)⟫_ℂ := by
  rw [trunc,LinearMap.add_apply,LinearMap.add_apply,map_add,map_add,
    inner_add_left,inner_add_right,adj,adj',add_comm]

theorem canonical (s : Finset Momentum) (a b : Momentum → ℂ) :
    death s a * birth s b = birth s b * death s a + (∑ k ∈ s, link a b k) • (1:Op) := by
  rw [death,Finset.sum_mul,Finset.mul_sum,Finset.sum_smul,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [birth,Finset.mul_sum,Finset.sum_mul,← Finset.sum_ite_eq_of_mem s k
    (fun l => link a b l • (1:Op)) hk,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [smul_mul_assoc,mul_smul_comm,smul_smul]
  split
  · subst l
    rw [l_r,smul_add,link,mul_comm (b k)]
  · rename_i h
    rw [l_r_ne h,add_zero,mul_comm]

theorem finite_comm (s : Finset Momentum) (a b : Momentum → ℂ) :
    trunc s a * trunc s b - trunc s b * trunc s a =
      (∑ k ∈ s, skew a b k) • (1:Op) := by
  have hr : birth s a * birth s b = birth s b * birth s a := by
    rw [birth,birth,Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by
      rw [Finset.mul_sum,Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => by
        rw [smul_mul_assoc,mul_smul_comm,smul_mul_assoc,mul_smul_comm,r_r,smul_comm]
  have hl : death s a * death s b = death s b * death s a := by
    rw [death,death,Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by
      rw [Finset.mul_sum,Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => by
        rw [smul_mul_assoc,mul_smul_comm,smul_mul_assoc,mul_smul_comm,l_l,smul_comm]
  simp only [trunc,add_mul,mul_add,hr,hl,canonical,skew,Finset.sum_sub_distrib]
  rw [sub_smul (∑ k ∈ s, link a b k) (∑ k ∈ s, link b a k) (1:Op)]
  abel

#print axioms sym
#print axioms canonical
#print axioms finite_comm
end Particles
end ADM.Slice.WaveSharp
