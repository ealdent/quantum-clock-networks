import SplitSqueezeDilateBase

/-! # Contraction of the full squeezed vacuum under amplitude reduction -/
noncomputable section
namespace ADM.Split.Squeeze
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM Repeat FlatPair
open scoped BigOperators Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 950000
set_option maxRecDepth 3000
variable {n : ℕ}
attribute [local irreducible] SplitADM.kinetic SplitADM.potential Moment.cell Moment.A

theorem state_norm_sq (n : ℕ) (d r : ℝ) :
    ‖Finite.embed (state n d r)‖^2 = ∑ k ∈ Ico 2 11,
      ‖(d : ℂ)^k‖^2 * ‖Finite.embed (∑ x, (band n r k x).wick (Fock n) 1)‖^2 := by
  rw [state_degrees]
  exact block_sum_pythagoras _ _ _ fun k _ => band_length r k

theorem state_vacuum (n : ℕ) (d r : ℝ) :
    ⟪Finite.embed (state n d r),Finite.embed (1 : Repeat.State)⟫_ℂ = 0 := by
  rw [state_degrees,map_sum,sum_inner]
  refine sum_eq_zero fun k hk => ?_
  rw [map_smul,inner_smul_left,map_sum,sum_inner]
  apply mul_eq_zero_of_right
  refine sum_eq_zero fun x _ => ?_
  rw [Finite.realizes.inner]
  have hk0 : k ≠ 0 := (lt_of_lt_of_le (by decide : 0 < 2) (mem_Ico.mp hk).1).ne'
  have h₀ : (Block.atom (ι := Addr n Slot) 1 []).On (fun l => l.length = 0) :=
    Block.on_atom 1 rfl
  simpa only [Block.wick_atom,Complex.ofReal_one,one_smul,Family.W_nil,Module.End.one_apply]
    using block_gram_degree hk0 (band_length r k x) h₀

theorem corrected_norm_sq (n : ℕ) (d r : ℝ) (c : ℂ) :
    ‖Finite.embed (state n d r - c • (1 : Repeat.State))‖^2 =
      ‖Finite.embed (state n d r)‖^2 + ‖c‖^2 := by
  have h : ‖Finite.embed (1 : Repeat.State)‖^2 = 1 := by
    rw [←inner_self_eq_norm_sq (𝕜 := ℂ),Finite.realizes.inner,Grid.gram_unit,
      MvPolynomial.coeff_zero_one,RCLike.one_re]
  rw [map_sub,map_smul,norm_sub_sq (𝕜 := ℂ),inner_smul_right,state_vacuum,mul_zero,
    RCLike.zero_re,mul_zero,sub_zero,norm_smul,mul_pow,h,mul_one]

private theorem width_bound (n : ℕ) (d r t : ℝ) (ht : |t| ≤ 1) :
    ‖Finite.embed (state n (t*d) r)‖ ≤ t^2 * ‖Finite.embed (state n d r)‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,state_norm_sq,state_norm_sq,Finset.mul_sum]
  refine sum_le_sum fun k hk => ?_
  have h : |t|^k ≤ t^2 := (pow_le_pow_of_le_one (abs_nonneg t) ht (mem_Ico.mp hk).1).trans_eq
    (sq_abs t)
  rw [Complex.ofReal_mul,mul_pow,norm_mul,mul_pow,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,←mul_assoc ((t^2)^2)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h 2) (sq_nonneg _)) (sq_nonneg _)

/-- No assumption on the size of the original amplitude or momentum ratio is required. -/
theorem reduce_width {n : ℕ} (d r t : ℝ) (ht : |t| ≤ 1) (c : ℂ) :
    ‖Finite.embed (state n (t*d) r)‖ ≤
      t^2 * ‖Finite.embed (state n d r - c • (1 : Repeat.State))‖ := by
  refine (width_bound n d r t ht).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg t))
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [corrected_norm_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

#print axioms state_norm_sq
#print axioms state_vacuum
#print axioms corrected_norm_sq
#print axioms reduce_width
end ADM.Split.Squeeze
