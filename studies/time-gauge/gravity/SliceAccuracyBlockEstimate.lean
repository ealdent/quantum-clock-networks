import SliceAccuracyBlockSplit

/-! # Uniform estimates for refinement of a sharp geometry measurement -/
noncomputable section
namespace ADM.Slice.Accuracy
open Pair
open scoped InnerProductSpace
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1500000

variable {ι σ : Type} [Fintype ι] [DecidableEq σ] {ε δ : ℝ}

variable [Fintype σ] (D : Device ι) (s : ι → σ) (hs : Function.Surjective s)
  {Q : σ → Op D.H} {L : ℝ}

private theorem topup_norm (hq : SharpBlocks Q)
    (hc : ∀ u, ‖Q u - grouped s D.effect u‖ ≤ ε) (u : σ) (i : ι) :
    ‖Q u * supplement D s hs u i * Q u‖ ≤ ε := by
  unfold supplement
  split
  · have he : Q u * (1 - grouped s D.effect u) = Q u * (Q u - grouped s D.effect u) := by
      rw [mul_sub,mul_one,mul_sub,hq.idem]
    rw [he]
    refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (hq.norm _)).trans ?_)
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (hq.norm _)).trans (hc _))
  rw [mul_zero,zero_mul,norm_zero]
  exact (norm_nonneg _).trans (hc u)

/-- A bound on amplitude leaking outside the chosen projection controls
the recovery of the original effects. The two leakage terms have equal
norm by self-adjointness. -/
theorem splitBlocks_distance (hq : SharpBlocks Q)
    (hc : ∀ u, ‖Q u - grouped s D.effect u‖ ≤ ε)
    (i : ι) (hl : ‖D.effect i * (1 - Q (s i))‖ ≤ L) :
    ‖splitBlocks D s hs Q i - D.effect i‖ ≤ 2*L + ε := by
  let A := D.effect i
  let W := Q (s i)
  let S := supplement D s hs (s i) i
  have hl' : ‖A * (W-1)‖ ≤ L := by
    rw [← neg_sub 1 W,mul_neg,norm_neg]
    exact hl
  have hr : ‖(W-1) * A‖ ≤ L := by
    have hw : IsSelfAdjoint (W-1) := (hq.self _).sub (IsSelfAdjoint.one _)
    rw [← norm_star ((W-1) * A),star_mul,hw.star_eq,(show star A = A from (D.self i).star_eq)]
    exact hl'
  have hx : ‖W * (A * (W-1))‖ ≤ L :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (hq.norm _)).trans hl')
  have he : splitBlocks D s hs Q i - D.effect i =
      W * (A * (W-1)) + (W-1) * A + W * S * W := by
    change W * (A + S) * W - A = _
    rw [mul_add, add_mul, mul_sub A, mul_one, mul_sub, sub_mul, one_mul,mul_assoc W A]
    abel
  rw [he,two_mul]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hx hr))
    (topup_norm D s hs hq hc _ _))

/-- Control by the grouped approximation alone. This does not assume any
estimates for the original off-block products. -/
theorem splitBlocks_close (hq : SharpBlocks Q)
    (hc : ∀ u, ‖Q u - grouped s D.effect u‖ ≤ ε) (i : ι) :
    ‖splitBlocks D s hs Q i - D.effect i‖ ≤ 2*Real.sqrt ε + ε := by
  apply splitBlocks_distance D s hs hq hc
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (Real.sqrt_nonneg ε)
  intro x hx
  let y := (1-Q (s i)) x
  have hy : ‖y‖ ≤ 1 := by
    exact ((1-Q (s i)).le_opNorm x).trans (by rw [hx,mul_one]; exact hq.compl_norm _)
  have hz : Q (s i) y = 0 := by
    change Q (s i) ((1-Q (s i)) x) = 0
    rw [← ContinuousLinearMap.mul_apply, mul_sub,mul_one,hq.idem,sub_self,
      ContinuousLinearMap.zero_apply]
  let A := grouped s D.effect (s i) - Q (s i)
  have ha : ‖A‖ ≤ ε := by
    unfold A
    rw [norm_sub_rev]
    exact hc _
  have hb : A y = grouped s D.effect (s i) y := by
    simp only [A, ContinuousLinearMap.sub_apply,hz,sub_zero]
  have hv : ‖A y‖ ≤ ε :=
    (A.le_opNorm y).trans ((mul_le_of_le_one_right (norm_nonneg _) hy).trans ha)
  change ‖D.effect i y‖ ≤ Real.sqrt ε
  apply Real.le_sqrt_of_sq_le
  refine (grouped_dominates D s i y).trans ?_
  rw [← hb]
  exact (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hy).trans hv))

/-- Under original unlike-product bounds no square-root loss is necessary. -/
theorem splitBlocks_linear (hq : SharpBlocks Q)
    (hc : ∀ u, ‖Q u - grouped s D.effect u‖ ≤ ε) (hd : 0 ≤ δ)
    (hx : ∀ i j, s i ≠ s j → ‖D.effect i * D.effect j‖ ≤ δ) (i : ι) :
    ‖splitBlocks D s hs Q i - D.effect i‖ ≤ 3*ε + 2*(Fintype.card ι:ℝ)*δ := by
  have he : 1 - Q (s i) = (1 - grouped s D.effect (s i)) +
      (grouped s D.effect (s i) - Q (s i)) := by abel
  rw [show 3*ε + 2*(Fintype.card ι:ℝ)*δ =
      2*((Fintype.card ι:ℝ)*δ + ε) + ε by ring]
  apply splitBlocks_distance D s hs hq hc
  rw [he,mul_add]
  refine (norm_add_le _ _).trans (add_le_add (grouped_leak D s hd hx i) ?_)
  refine (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
    (effect_norm D.self D.pos D.total i)).trans ?_)
  rw [norm_sub_rev]
  exact hc _

#print axioms splitBlocks_distance
#print axioms splitBlocks_close
#print axioms splitBlocks_linear
end ADM.Slice.Accuracy
