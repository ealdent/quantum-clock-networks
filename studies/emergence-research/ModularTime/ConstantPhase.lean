import ModularTime.Distance

/-! A second-order separation estimate at the constant phase. -/
namespace ModularTime.Traces
open Real Finset Set MeasureTheory Returns Unwrap Comparison
open scoped ComplexConjugate
noncomputable section
variable {J : Type*} [Fintype J] {d : ℕ} {T S : J → ℝ} {o : J}
  {F : Dates.Sites d → ℝ} {B : Projection J} {i w : Dates.Sites d}

omit [Fintype J] in
theorem square_chord {z : J → ℂ} (a : z ∈ torus J) :
    squares (z-1) = -((z-1)+(fun j => conj ((z-1) j))) := by
  funext j
  have h := exact_normal (y := (1:J → ℂ)) (fun _ => norm_one) a j
  simp only [normal,Pi.one_apply,map_one,mul_one] at h
  rw [squares,Pi.neg_apply,Pi.add_apply,Complex.add_conj,← Complex.ofReal_neg]
  exact congrArg Complex.ofReal (by linarith)

theorem center (c : cuts B F T) (n : Squares.noSquares (hull F T))
    (h : closedUnderNeg F) (p : ∀ v, v-B v ∈ hull F T)
    (z₀ : B 1 = 0) (o : J) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ torus J, z o = 1 → ‖z-1‖ ≤ 1 →
      ‖z-1‖^2 ≤ C*((2+‖B‖)*‖B z‖+‖z-1‖*‖z-1‖^2) := by
  obtain ⟨C,w,l⟩ := shape c n o
  refine ⟨C,w,fun z m v u => ?_⟩
  have e : B (z-1) = B z := by rw [map_sub,z₀,sub_zero]
  have q : ‖B (squares (z-1))‖ ≤ (1+‖B‖)*‖B z‖ := by
    rw [square_chord m,map_neg,norm_neg,map_add,add_mul,one_mul]
    refine (norm_add_le _ _).trans ?_
    simpa only [e] using add_le_add le_rfl (real_bound c h p (z-1))
  apply (l _ (show (z-1) o = 0 from sub_eq_zero.mpr v)).trans
  apply mul_le_mul_of_nonneg_left _ w.le
  rw [e,mul_add]
  have k := quadratic (y := (1:J → ℂ)) (fun _ => norm_one) m
  have y := mul_le_mul_of_nonneg_left k (norm_nonneg (z-1))
  change ‖z-1‖ * ‖B z‖ + ‖z-1‖ * ‖normal 1 (z-1)‖ + _ ≤ _
  linarith [mul_le_of_le_one_left (norm_nonneg (B z)) u]

end
end ModularTime.Traces
