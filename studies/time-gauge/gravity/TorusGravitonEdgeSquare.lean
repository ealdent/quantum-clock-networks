import TorusGravitonEdgeOperator

/-! # The tapered shift square has a product of adjacent weights -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.Edge
open scoped InnerProductSpace ComplexConjugate
open LatticeCharge (Site)
open AntiWick.Infinite (End neutral Space)
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 850000
variable {i j : Site} {L M n m : ℕ} {x : ↥neutral} {z : ℂ}

theorem shift_append (i : Site) (L : ℕ) :
    shift i L = ∑ n ∈ Finset.range (L+1), (taper L n:ℂ) • restricted i n (n+1) := by
  rw [Finset.sum_range_succ,taper_high (le_refl L),Complex.ofReal_zero]
  refine ContinuousLinearMap.ext fun x => ?_
  rw [shift,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,zero_smul,add_zero]

theorem shift_sq (i : Site) (L : ℕ) :
    shift i L ^ 2 = ∑ n ∈ Finset.range L, ((taper L n * taper L (n+1):ℝ):ℂ) •
      restricted i n (n+2) := by
  rw [sq]
  conv_lhs => rhs; rw [shift_append]
  rw [shift,Finset.sum_mul]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.mul_sum,Finset.sum_eq_single_of_mem (n+1)
    (Finset.mem_range.mpr (Nat.succ_lt_succ (Finset.mem_range.mp hn))),
    wave_smul_mul,wave_mul_smul,restricted_mul,if_pos rfl,smul_smul,Complex.ofReal_mul]
  intro m _ hm
  rw [wave_smul_mul,wave_mul_smul,restricted_mul,if_neg (Ne.symm hm),wave_smul_zero,wave_smul_zero]

theorem shift_sq_entry (i : Site) (L : ℕ) (x : ↥neutral) :
    ⟪x,(shift i L ^ 2) x⟫_ℂ =
    ∑ n ∈ Finset.range L, ((taper L n * taper L (n+1):ℝ):ℂ) * unitEntry i x.val n (n+2) := by
  simp only [shift_sq,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,inner_sum,
    inner_smul_right,restricted_entry]

theorem moment_difference (i : Site) (L : ℕ) (x : ↥neutral) :
    moment L 2 (unitEntry i x.val) - ⟪x,(shift i L ^ 2) x⟫_ℂ =
    ∑ n ∈ Finset.range L, ((taper L n * (1-taper L (n+1)):ℝ):ℂ) *
      unitEntry i x.val n (n+2) := by
  rw [moment,shift_sq_entry,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← sub_mul,← Complex.ofReal_sub,mul_sub,mul_one]

#print axioms shift_append
#print axioms shift_sq
#print axioms shift_sq_entry
#print axioms moment_difference

end ADM.Quantum.Osgood.Pair.Edge
