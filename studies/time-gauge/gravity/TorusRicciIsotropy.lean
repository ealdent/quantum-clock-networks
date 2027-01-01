import TorusRicciMatrix

/-! # Rigidity of an invertible scalar action on the second exterior power in 3D -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Homogeneous.Einstein
open TorusSpace Wheeler Filter Set
open scoped Topology ContDiff Matrix
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000

/-- The second minors in the coordinate basis. -/
def UniformMinors (K : M) (κ : ℝ) : Prop :=
  ∀ i j k l, K i k * K j l - K i l * K j k =
    κ * ((1:M) i k * (1:M) j l - (1:M) i l * (1:M) j k)

private theorem third (i j : I) : ∃ k : I, i ≠ k ∧ j ≠ k := by
  fin_cases i <;> fin_cases j <;> decide

namespace UniformMinors
variable {K : M} {κ : ℝ} (h : UniformMinors K κ) (hk : κ ≠ 0)
include h hk

theorem off {i j : I} (hne : i ≠ j) : K i j = 0 := by
  obtain ⟨k,hi,hj⟩ := third i j
  have a := h i k i k
  have b := h i k j k
  have d := h i k i j
  simp only [Matrix.one_apply,if_true,if_neg hi,if_neg hi.symm,if_neg hj.symm,
    if_neg hne,mul_zero,sub_zero,mul_one] at a b d
  apply (mul_eq_zero.mp (show κ * K i j = 0 from ?_)).resolve_left hk
  linear_combination K i i * b + K i k * d - K i j * a

theorem principal {i j : I} (hne : i ≠ j) : K i i * K j j = κ := by
  simpa [Matrix.one_apply,hne,h.off hk hne] using h i j i j

theorem diag (i j : I) : K i i = K j j := by
  obtain ⟨k,hi,hj⟩ := third i j
  have a := h.principal hk hi
  have b := h.principal hk hj
  exact mul_right_cancel₀ (right_ne_zero_of_mul (a.trans_ne hk)) (a.trans b.symm)

theorem scalar : K = K 0 0 • (1:M) := by
  ext i j
  by_cases he : i = j
  · subst j
    simpa [Matrix.one_apply] using h.diag hk i 0
  · simpa [Matrix.one_apply,he] using h.off hk he

end UniformMinors

#print axioms UniformMinors.scalar
end ADM.Quantum.TorusAtlas.Homogeneous.Einstein
