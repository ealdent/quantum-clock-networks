import ModularTime.PairLinearity

open Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace ModularTime.Comparison.Noise
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace Frame
variable (C : Frame H) {a b : ℝ}

def tailVec (z : ℂ) := coeff z • C.k z

theorem tail_ortho (z : ℂ) : ⟪C.g,C.tailVec z⟫_ℂ = 0 := by
  rw [tailVec,inner_smul_right,C.normal,mul_zero]

theorem plus_tail (z : ℂ) : ‖C.g+C.tailVec z‖^2 = 1+‖C.tailVec z‖^2 := by
  have t : ⟪C.g,-(C.tailVec z)⟫_ℂ = 0 := by rw [inner_neg_right,tail_ortho,neg_zero]
  rw [← sub_neg_eq_add,orth_norm t,norm_neg,C.norm_ground]

theorem minus_tail (z : ℂ) : ‖C.g-C.tailVec z‖^2 = 1+‖C.tailVec z‖^2 := by
  rw [orth_norm (C.tail_ortho z),C.norm_ground]

theorem mass_tail (p : 0 < a) (q : a < 1) (t : ℝ) :
    1+‖C.tailVec (node a t)‖^2 = 1/a :=
  (C.plus_tail _).symm.trans (C.raw_sq p q t)

theorem tail_cross {z w : ℂ} (h : ‖z‖ < 1) (l : ‖w‖ < 1) :
    0 < (⟪C.tailVec z,C.tailVec w⟫_ℂ).re := by
  rw [tailVec,tailVec,inner_smul_left,inner_smul_right,C.gram _ _ h l,overlap_eq h l,
    one_div,Complex.inv_re]
  have v : 0 < (conj (cayley z)+cayley w).re := by
    rw [Complex.add_re,Complex.conj_re]
    exact add_pos (positive_chart h) (positive_chart l)
  apply div_pos v
  rw [Complex.normSq_eq_norm_sq]
  have n : conj (cayley z)+cayley w ≠ 0 := by intro e;rw [e] at v;exact lt_irrefl _ v
  positivity

end Frame

end ModularTime.Comparison.Noise
end
