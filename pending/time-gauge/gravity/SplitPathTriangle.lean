import SplitPathTaylor

/-! # A total-degree Taylor approximation to two successive unitary translations -/
noncomputable section
namespace ADM.Split.Finite.Path
open Filter Finset
open scoped InnerProductSpace Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 950000
set_option maxRecDepth 3000


variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def triangle (A B : Slice.Pair.Op H) (n : ℕ) : Slice.Pair.Op H :=
  ∑ k ∈ range n, coefficient k • (sectionOp A (n-k) * B^k)

variable {A B : Slice.Pair.Op H} {W Z : ℝ → Slice.Pair.Op H}

/-- The remainder only involves ordered powers of total degree n on the original vector. -/
theorem triangle_error (hw : Slice.GroupLaw W) (hz : Slice.GroupLaw Z)
    (hd : ∀ t x, HasDerivAt (fun r => W r x) (-Complex.I • W t (A x)) t)
    (he : ∀ t x, HasDerivAt (fun r => Z r x) (-Complex.I • Z t (B x)) t)
    (n : ℕ) (x : H) :
    ‖W 1 (Z 1 x) - triangle A B n x‖ ≤
      ∑ k ∈ range (n+1), ‖((A^(n-k)) * (B^k)) x‖ /
        (((n-k).factorial:ℝ) * (k.factorial:ℝ)) := by
  rw [sum_range_succ,←dist_eq_norm]
  refine (dist_triangle _ (W 1 (sectionOp B n x)) _).trans ?_
  rw [add_comm _ (‖(A^(n-n) * _) x‖ / _)]
  apply add_le_add
  · rw [dist_eq_norm,←map_sub,SplitWick.Recovery.unitary_norm hw,Nat.sub_self,pow_zero,
      one_mul,Nat.factorial_zero,Nat.cast_one,one_mul]
    exact section_error hz he n x
  rw [dist_eq_norm,sectionOp,triangle,ContinuousLinearMap.sum_apply,map_sum,
    ContinuousLinearMap.sum_apply,←sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
  rw [ContinuousLinearMap.smul_apply,map_smul,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.mul_apply,←smul_sub,norm_smul,coefficient_norm]
  refine (mul_le_mul_of_nonneg_left (section_error hw hd (n-k) ((B^k) x))
    (by positivity)).trans_eq ?_
  rw [ContinuousLinearMap.mul_apply,div_mul_eq_div_div]
  ring

#print axioms triangle
#print axioms triangle_error
end ADM.Split.Finite.Path
