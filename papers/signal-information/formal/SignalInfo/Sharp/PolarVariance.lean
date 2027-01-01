import SignalInfo.Sharp.Observable

/-! The polar observable has a second moment at most its first moment
in the tested state. The diagonal of its square fixes the norms of its
block columns, so trace-norm duality applies to every block of the square. -/
noncomputable section
namespace SignalRead.Sharp
open SignalRead.GMT SignalInfo Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

/-- The observable attaining the weighted sum also satisfies the second
moment bound in `X`, including when some weights vanish. -/
theorem polarVariance [Nonempty E] {X : CMat (Fin n × E)} (a : X.PosSemidef)
    {v : Fin n → ℝ} (hv : ∀ i, 0 ≤ v i) (sv : ∑ i, v i ^ 2 = 1) :
    ∃ T : CMat (Fin n × E), ∃ t : T.IsHermitian, (∀ z, t.eigenvalues z ≤ 1) ∧
      (∀ i, blk T i i = v i ^ 2 • (1 : CMat E)) ∧
      (∀ i, blk (T * T) i i = v i ^ 2 • (1 : CMat E)) ∧
      (X * T).trace.re = ∑ i, ∑ j, v i * v j * nuclear (blk X i j) ∧
      (X * (T * T)).trace.re ≤ (X * T).trace.re := by
  obtain ⟨T,t,upper,diag,second,first⟩ := polarObservable a hv sv
  refine ⟨T,t,upper,diag,second,first,?_⟩
  let C (i : Fin n) := T * J (E := E) i
  have gram (i j : Fin n) : (C i)ᴴ * C j = blk (T * T) i j := by
    unfold C
    rw [conjTranspose_mul,t.eq,← compress]
    simp only [Matrix.mul_assoc]
  have colNorm (i : Fin n) : ‖C i‖ = v i := by
    apply (sq_eq_sq₀ (norm_nonneg _) (hv i)).mp
    rw [sq,← l2_opNorm_conjTranspose_mul_self,gram,second,scale,
      abs_of_nonneg (sq_nonneg _),norm_one,mul_one]
  have bound (i j : Fin n) : ‖blk (T * T) j i‖ ≤ v i * v j := by
    rw [← gram]
    apply (l2_opNorm_mul _ _).trans
    rw [l2_opNorm_conjTranspose,colNorm,colNorm,mul_comm]
  have scaled (A R : CMat E) {r : ℝ} (h : ‖R‖ ≤ r) :
      (A * R).trace.re ≤ r * nuclear A := by
    rcases ((norm_nonneg R).trans h).eq_or_lt with e | p
    · have z := norm_le_zero_iff.mp (h.trans_eq e.symm)
      simp [z,← e]
    have c : ‖r⁻¹ • R‖ ≤ 1 := by
      rw [scale,abs_of_pos (inv_pos.mpr p),inv_mul_le_iff₀ p,mul_one]
      exact h
    have d := dual_norm A _ c
    rwa [Matrix.mul_smul,trace_smul,Complex.smul_re,smul_eq_mul,inv_mul_le_iff₀ p] at d
  have blocks : (X * (T * T)).trace =
      ∑ i, ∑ j, (blk X i j * blk (T * T) j i).trace :=
    trace_blocks X (Matrix.of (blk (T * T)))
  rw [first,blocks,Complex.re_sum]
  refine sum_le_sum fun i _ => ?_
  rw [Complex.re_sum]
  exact sum_le_sum fun j _ => scaled _ _ (bound i j)

end SignalRead.Sharp
