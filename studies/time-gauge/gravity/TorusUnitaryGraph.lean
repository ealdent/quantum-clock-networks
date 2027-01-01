import TorusUnitaryUniform

/-! # Simultaneous convergence of the operators and their time derivatives -/
noncomputable section
namespace ADM.Quantum.TorusUnitary
open Set Filter
open scoped Topology InnerProductSpace NNReal ComplexConjugate
set_option synthInstance.maxHeartbeats 210000
set_option synthInstance.maxSize 2300
set_option maxHeartbeats 800000

namespace Path
attribute [local instance] realE
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable (A B : Path E) (κ s t : ℝ)

theorem derivative :
    deriv (A.U κ s) t = A.generator κ t * A.U κ s t :=
  (A.U_derivative κ s t).deriv

theorem derivative_comparison {δ M : ℝ} (hd : ‖A.H t - B.H t‖ ≤ δ)
    (hM : ‖B.generator κ t‖ ≤ M) :
    ‖deriv (A.U κ s) t - deriv (B.U κ s) t‖ ≤
      |κ| * δ + M * ‖A.U κ s t - B.U κ s t‖ := by
  have e : deriv (A.U κ s) t - deriv (B.U κ s) t =
      (A.generator κ t - B.generator κ t) * A.U κ s t +
        B.generator κ t * (A.U κ s t - B.U κ s t) := by
    rw [derivative,derivative,sub_mul,mul_sub,← add_sub_assoc,sub_add_cancel]
  rw [e]
  apply (norm_add_le _ _).trans
  refine add_le_add ((norm_mul_le _ _).trans ?_) ((norm_mul_le _ _).trans ?_)
  · rw [generator_sub_norm]
    exact (mul_le_of_le_one_right (by positivity) (A.U_norm_le κ s t)).trans
      (mul_le_mul_of_nonneg_left hd (abs_nonneg _))
  · exact mul_le_mul_of_nonneg_right hM (norm_nonneg _)

theorem uniform_derivative {α : Type} {l : Filter α} {a b : ℝ} (F : α → Path E)
    (h : ∀ ε > 0, ∀ᶠ i in l, ∀ r ∈ Icc a b, ‖(F i).H r - A.H r‖ < ε) :
    ∀ ε > 0, ∀ᶠ i in l, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      ‖deriv ((F i).U κ s) t - deriv (A.U κ s) t‖ < ε := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f:=A.generator κ) (s:=Icc a b) (A.generator_continuous κ).continuousOn
  intro ε he
  let δ := ε / (|κ| + |M| + 1)
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [h δ hd,A.uniform κ F h δ hd] with i hi hu
  intro u hu' v hv'
  have hM' : ‖A.generator κ v‖ ≤ |M| := (hM v hv').trans (le_abs_self _)
  refine ((F i).derivative_comparison A κ u v (hi v hv').le hM').trans_lt ?_
  calc
    _ ≤ |κ| * δ + |M| * δ := add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (hu u hu' v hv').le (abs_nonneg _))
    _ = (|κ| + |M|) * δ := (add_mul _ _ _).symm
    _ < (|κ| + |M| + 1) * δ := mul_lt_mul_of_pos_right (lt_add_one _) hd
    _ = ε := mul_div_cancel₀ _ (by positivity)

#print axioms derivative_comparison
#print axioms uniform_derivative

end Path
end ADM.Quantum.TorusUnitary
