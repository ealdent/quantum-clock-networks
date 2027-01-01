import ClockFlow.FunctionTest

/-! The original source cannot be continuously divided by a
factor vanishing anywhere on the circle. No Fourier transform is used. -/
noncomputable section
namespace ClockFlow.Calibration
open Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {U X : E ≃ₗᵢ[ℂ] E} {e : E}
open Filter Topology
variable {K : Set ℂ}

structure Source (U : E ≃ₗᵢ[ℂ] E) (e : E) : Prop where
  unit : ‖e‖ = 1
  quiet : ∀ n : ℕ, inner ℂ (U ((U^n) e)) e = 0

theorem Source.no_division (h : Source U e) (z : ℂ) (p : ‖z‖ = 1) (y : E) :
    U y - z • y ≠ e := by
  intro l
  let Y (n : ℕ) := (U^n) y - z^n • y
  have t (n : ℕ) : Y (n+1) = U (Y n) + z^n • e := by
    unfold Y
    rw [succ_op,map_sub,map_smul,← l,smul_sub,smul_smul,pow_succ]
    abel
  have k (n : ℕ) : Ahead U e (Y n) ∧ ‖Y n‖^2 = n := by
    induction n with
    | zero =>
      have zero : Y 0 = 0 := by simp [Y]
      rw [zero]
      exact ⟨fun _ _ => inner_zero_left _,by simp⟩
    | succ n ih =>
      have q : inner ℂ (U (Y n)) e = 0 := by
        rw [U.inner_map_eq_flip]
        apply ih.1
        intro j
        rw [← U.inner_map_eq_flip,h.quiet]
      rw [t]
      constructor
      · simpa only [neg_smul,sub_neg_eq_add] using
          (ih.1.shift.sub begin_here (-(z^n)))
      · rw [sq,norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
          (by rw [inner_smul_right,q,mul_zero] : inner ℂ (U (Y n)) (z^n • e) = 0),
          U.norm_map,← sq,ih.2,norm_smul,norm_pow,h.unit,p]
        simp
  obtain ⟨n,hn⟩ := exists_nat_gt ((‖y‖+‖y‖)^2)
  have d : ‖Y n‖ ≤ ‖y‖+‖y‖ := by
    apply (norm_sub_le _ _).trans
    rw [(U^n).norm_map,norm_smul,norm_pow,p,one_pow,one_mul]
  exact hn.not_ge ((k n).2 ▸ pow_le_pow_left₀ (norm_nonneg _) d 2)

end ClockFlow.Calibration
