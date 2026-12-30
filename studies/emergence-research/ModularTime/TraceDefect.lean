import ModularTime.TraceContraction
noncomputable section
namespace ModularTime.Comparison.Defect
open Matrix Finset
open scoped Matrix.Norms.Frobenius ComplexConjugate
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {L A V U X : M I} {d : ℝ}

theorem telescope (step : L*Lᴴ = 1-V*Vᴴ) (X : M I) (m : ℕ) :
    (∑ j ∈ range m, ‖Lᴴ*(Vᴴ^j*X)‖^2) + ‖Vᴴ^m*X‖^2 = ‖X‖^2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,pow_succ' Vᴴ m,Matrix.mul_assoc,
      add_assoc,conserve step,ih]

theorem small_power (step : L*Lᴴ = 1-V*Vᴴ) (X : M I) {m : ℕ} (p : 0 < m) :
    ∃ j < m, ‖Lᴴ*(Vᴴ^j*X)‖ ≤ ‖X‖ / Real.sqrt m := by
  by_contra! bad
  have z : 0 < (m:ℝ) := by exact_mod_cast p
  have e : ‖X‖^2 < ∑ j ∈ range m, ‖Lᴴ*(Vᴴ^j*X)‖^2 := by
    calc
      _ = ∑ _j ∈ range m, (‖X‖ / Real.sqrt m)^2 := by
        rw [sum_const,card_range,nsmul_eq_mul,div_pow,Real.sq_sqrt z.le]
        field_simp
      _ < _ := sum_lt_sum_of_nonempty (nonempty_range_iff.mpr p.ne')
        fun j hj => pow_lt_pow_left₀ (bad _ (mem_range.mp hj)) (by positivity) (by decide)
  linarith [telescope step X m,sq_nonneg ‖Vᴴ^m * X‖]

theorem single (step : L*Lᴴ = 1-V*Vᴴ) (h : defect A V d)
    (z : 0 ≤ d) (X : M I) (j : ℕ) :
    ‖Lᴴ*(Aᴴ*X)‖ - ‖Lᴴ*(Vᴴ^j*(Aᴴ*X))‖ ≤ j*d*‖1-V‖ * ‖X‖ := by
  have f : Lᴴ*(Aᴴ*X) - Lᴴ*(Vᴴ^j*(Aᴴ*X)) = (A*(1-V^j)*L)ᴴ * X := by
    simp only [conjTranspose_mul,conjTranspose_sub,conjTranspose_pow,
      Matrix.mul_assoc,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub]
  apply (norm_sub_norm_le _ _).trans
  rw [f]
  apply (frobenius_norm_mul _ _).trans
  rw [frobenius_norm_conjTranspose]
  exact mul_le_mul_of_nonneg_right (commute_bound step h z j) (norm_nonneg _)

/-- Testing on all matrices includes single-column matrices, hence also
the induced operator norm estimate. The norms displayed are Frobenius. -/
theorem contraction_defect (step : L*Lᴴ = 1-V*Vᴴ) (h : defect A V d)
    (z : 0 ≤ d) (a : ∀ X, ‖Aᴴ * X‖ ≤ ‖X‖) {m : ℕ} (p : 0 < m)
    (X : M I) : ‖Lᴴ * (Aᴴ * X)‖ ≤
      (1/Real.sqrt m + m*d*‖1-V‖) * ‖X‖ := by
  obtain ⟨j,g,q⟩ := small_power step (Aᴴ*X) p
  have l := (single step h z X j).trans
    (show (j:ℝ)*d*‖1-V‖*‖X‖ ≤ m*d*‖1-V‖*‖X‖ by
      gcongr)
  have u := q.trans (div_le_div_of_nonneg_right (a X) (Real.sqrt_nonneg _))
  rw [add_mul,one_div,inv_mul_eq_div]
  exact (sub_le_iff_le_add'.mp l).trans (add_le_add_right u _)

end ModularTime.Comparison.Defect
end
