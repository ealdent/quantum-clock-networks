import SliceContinuousDominanceBase

/-! # Solving the discrete Lyapunov equation in operator norm -/
noncomputable section
namespace ADM.Slice.Dominance
open Pair Filter Set
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1300000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {A B T U V Y H₀ H₁ H₂ : Op E} {a b : ℝ}

omit [CompleteSpace E] in
private theorem contract (T Y : Op E) :
    ‖T*Y*T‖ ≤ (‖T‖*‖T‖)*‖Y‖ := by
  refine (norm_mul_le _ _).trans ?_
  rw [mul_right_comm ‖T‖]
  exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)

omit [CompleteSpace E] in
private theorem strict (ht : ‖T‖ < 1) : ‖T‖*‖T‖ < 1 :=
  (mul_le_of_le_one_right (norm_nonneg _) ht.le).trans_lt ht

omit [CompleteSpace E] in
theorem stein_unique (ht : ‖T‖ < 1) (he : U-T*U*T = V-T*V*T) : U = V := by
  have h : U-V = T*(U-V)*T := by
    rw [mul_sub,sub_mul]
    calc
      _ = ((U-T*U*T)-(V-T*V*T)) + (T*U*T-T*V*T) := by abel
      _ = _ := by rw [he,sub_self,zero_add]
  by_contra hn
  have hu := contract T (U-V)
  have hl : ‖U-V‖ ≤ (‖T‖*‖T‖)*‖U-V‖ := (congrArg norm h).le.trans hu
  exact (not_lt_of_ge hl) (mul_lt_of_lt_one_left (norm_pos_iff.mpr (sub_ne_zero.mpr hn))
    (strict ht))

private def term (T B : Op E) : ℕ → Op E
  | 0 => B
  | n+1 => T * term T B n * T

private theorem term_pos (ht : IsSelfAdjoint T) (hb : Pos B) (n : ℕ) : Pos (term T B n) := by
  induction n with
  | zero => exact hb
  | succ n h => exact h.sandwich ht

private theorem term_sum (ht : ‖T‖ < 1) (B : Op E) : Summable (term T B) := by
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (mul_nonneg (norm_nonneg T) (norm_nonneg T))
      (strict ht)).mul_right ‖B‖) ?_
  intro n
  induction n with
  | zero => simp [term]
  | succ n h =>
    rw [term,pow_succ',mul_assoc (‖T‖*‖T‖)]
    exact (contract T _).trans
      (mul_le_mul_of_nonneg_left h (mul_nonneg (norm_nonneg T) (norm_nonneg T)))

/-- For a strict Hermitian contraction the inverse of Y ↦ Y - TYT is
positive on quadratic forms, also on an infinite dimensional space. -/
theorem stein (ht : IsSelfAdjoint T) (hn : ‖T‖ < 1) (hb : Pos B) :
    ∃ Y : Op E, Pos Y ∧ Y-T*Y*T = B := by
  let Y := ∑' n, term T B n
  have hs := term_sum hn B
  have he : Y - T*Y*T = B := by
    rw [sub_eq_iff_eq_add]
    have hh : T*Y*T = ∑' n, term T B (n+1) :=
      (((hs.hasSum.mul_left T).mul_right T).tsum_eq).symm
    rw [hh]
    exact hs.tsum_eq_zero_add
  refine ⟨Y,⟨?_,?_⟩,he⟩
  · apply stein_unique hn
    rw [he]
    have h := congrArg star he
    rwa [star_sub,star_mul,star_mul,ht.star_eq,hb.self.star_eq,← mul_assoc] at h
  · intro x
    have hh := (innerSL ℂ x).hasSum ((ContinuousLinearMap.apply ℂ E x).hasSum hs.hasSum)
    have hl := Complex.reCLM.hasSum hh
    rw [← show (∑' n, (⟪x,term T B n x⟫_ℂ).re) = (⟪x,Y x⟫_ℂ).re from hl.tsum_eq]
    exact tsum_nonneg fun n => (term_pos ht hb n).nonneg x

#print axioms stein_unique
#print axioms stein
end ADM.Slice.Dominance
