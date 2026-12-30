import ModularTime.AtomLeg

open Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace ModularTime.Comparison.Noise
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

namespace Frame
variable (C : Frame H) {z : ℂ}

theorem mismatch_bound (p : ‖z‖ < 1) (x : H) :
    ‖C.mismatch z x‖^2 ≤ (1+odds z)*(‖⟪C.g,x⟫_ℂ‖^2+gap z*‖⟪C.k z,x⟫_ℂ‖^2) := by
  have u := gap_pos p
  have r := norm_pos_iff.mpr (coef_ne p)
  unfold mismatch
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans
  rw [norm_mul,norm_div,Complex.norm_real,Real.norm_of_nonneg u.le,odds]
  field_simp
  linarith [mul_nonneg u.le (sq_nonneg (‖⟪C.g,x⟫_ℂ‖-‖coeff z‖*‖⟪C.k z,x⟫_ℂ‖))]

variable [CompleteSpace H]

theorem augmented_bound (p : ‖z‖ < 1) (x : H) :
    ‖C.augmented z x‖^2 ≤ (1+odds z)*‖x‖^2 := by
  have g := (C.acts (member.mpr p.le)).2
  let t := phase z*C.mismatch z x
  have h : ⟪C.leg z x,-t • C.g⟫_ℂ = 0 := by rw [inner_smul_right,flip (g.1 x),mul_zero]
  have e : ‖C.g‖^2 = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow,← square_ip,C.ground,Complex.ofReal_one]
  rw [formula,← sub_neg_eq_add,← neg_smul,orth_norm h,norm_smul,norm_neg,mul_pow,e,mul_one,
    norm_mul,unit_phase p,one_mul]
  linarith [C.mismatch_bound p x,g.2 x,
    mul_nonneg (odds_pos p).le (sq_nonneg ‖C.leg z x‖),congrArg (odds z * ·) (g.2 x)]

omit [CompleteSpace H] in
theorem norm_bound {T : H →L[ℂ] H} {c : ℝ} (r : 0 ≤ c)
    (a : ∀ x, ‖T x‖^2 ≤ c*‖x‖^2) : ‖T‖^2 ≤ c := by
  have t := T.opNorm_le_bound (Real.sqrt_nonneg c) (fun x => by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt r]
    exact a x)
  exact (pow_le_pow_left₀ (norm_nonneg _) t 2).trans_eq (Real.sq_sqrt r)

end Frame

end ModularTime.Comparison.Noise
end
