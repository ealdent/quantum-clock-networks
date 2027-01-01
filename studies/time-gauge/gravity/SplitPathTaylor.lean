import SplitGaussianPulseTaylor

/-! # Scalar Taylor control implies a norm remainder on a unitary orbit -/
noncomputable section
namespace ADM.Split.Finite.Path
open Filter Finset
open scoped InnerProductSpace Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 950000
set_option maxRecDepth 3000


variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def coefficient (n : ℕ) : ℂ := (-Complex.I)^n / (n.factorial:ℂ)

theorem coefficient_norm (n : ℕ) : ‖coefficient n‖ = 1 / (n.factorial:ℝ) := by
  rw [coefficient,norm_div,norm_pow,norm_neg,Complex.norm_I,one_pow,Complex.norm_natCast]

def sectionOp (A : Slice.Pair.Op H) (n : ℕ) : Slice.Pair.Op H :=
  ∑ k ∈ range n, coefficient k • A^k


variable {A : Slice.Pair.Op H} {W : ℝ → Slice.Pair.Op H}

/-- Only a group law and a recurrence for the orbit derivatives are used. -/
theorem section_error (hw : Slice.GroupLaw W)
    (hd : ∀ t x, HasDerivAt (fun r => W r x) (-Complex.I • W t (A x)) t)
    (n : ℕ) (x : H) :
    ‖W 1 x - sectionOp A n x‖ ≤ ‖(A^n) x‖ / (n.factorial:ℝ) := by
  cases n with
  | zero => simp [sectionOp,SplitWick.Recovery.unitary_norm hw]
  | succ n =>
    let z := W 1 x - sectionOp A (n+1) x
    let f := fun (k : ℕ) (r : ℝ) => ⟪z,W r ((A^k) x)⟫_ℂ
    have hder (k : ℕ) (r : ℝ) :
        HasDerivAt (f k) (-Complex.I * f (k+1) r) r := by
      have hh := (hasDerivAt_const r z).inner ℂ (hd r ((A^k) x))
      rw [inner_zero_left,add_zero,inner_smul_right] at hh
      unfold f
      rw [pow_succ',ContinuousLinearMap.mul_apply]
      exact hh
    have hb (r : ℝ) : ‖f (n+1) r‖ ≤ ‖z‖ * ‖(A^(n+1)) x‖ := by
      refine (norm_inner_le_norm _ _).trans_eq ?_
      rw [SplitWick.Recovery.unitary_norm hw]
    have hh := SplitWick.Recovery.scalar_remainder hder n hb
    have he : ⟪z,z⟫_ℂ = f 0 1 -
        ∑ k ∈ range (n+1), (-Complex.I)^k / (k.factorial:ℂ) * f k 0 := by
      unfold f
      conv_lhs => rhs; unfold z
      simp only [inner_sub_right,sectionOp,ContinuousLinearMap.sum_apply,inner_sum,
        ContinuousLinearMap.smul_apply,inner_smul_right,coefficient,hw.zero,pow_zero,
        ContinuousLinearMap.one_apply]
    rw [←he,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg
      (norm_nonneg _),norm_neg,Complex.norm_I,one_pow] at hh
    change ‖z‖ ≤ _
    by_cases hz : z = 0
    · rw [hz,norm_zero]
      positivity
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hz)
    refine (sq ‖z‖).symm.le.trans (hh.trans_eq ?_)
    ring

#print axioms coefficient
#print axioms coefficient_norm
#print axioms sectionOp
#print axioms section_error
end ADM.Split.Finite.Path
