import SliceAccuracyRoundCut

/-! # Sector estimates before the common normalization -/
noncomputable section
namespace ADM.Slice.Accuracy.Round
open Pair
open scoped InnerProductSpace
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 1350000

variable {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] {A : Op E}
open Branch.Sharp

/-- On the selected spectral sector the original effect has size at least
one half. The estimate is on arbitrary input vectors. -/
theorem snap_apply (ha : IsSelfAdjoint A) (x : E) : ‖snap A x‖ ≤ 2 * ‖A x‖ := by
  have hq := snap_projection A
  have hj : snap A * snap A = snap A := hq.isIdempotentElem
  have hb : (⟪snap A x,x⟫_ℂ).re = ‖snap A x‖^2 := by
    have he : ⟪snap A x,snap A x⟫_ℂ = ⟪x,(snap A * snap A) x⟫_ℂ :=
      hq.isSelfAdjoint.isSymmetric x (snap A x)
    have h' : ⟪snap A x,x⟫_ℂ = ⟪x,snap A x⟫_ℂ := hq.isSelfAdjoint.isSymmetric x x
    rw [hj] at he
    rw [h',← he]
    exact inner_self_eq_norm_sq (𝕜:=ℂ) _
  have h : 0 ≤ (⟪snap A x,(A+A-1) x⟫_ℂ).re :=
    cut_nonneg ((ha.add ha).sub (IsSelfAdjoint.one _)) x
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.one_apply,inner_sub_right,inner_add_right,Complex.sub_re,
    Complex.add_re,hb] at h
  have he := (Complex.re_le_norm ⟪snap A x,A x⟫_ℂ).trans (norm_inner_le_norm _ _)
  by_cases hz : ‖snap A x‖ = 0
  · rw [hz]
    positivity
  apply le_of_mul_le_mul_left _ ((norm_nonneg _).lt_of_ne (Ne.symm hz))
  linarith only [h,he]

theorem snap_mul (ha : IsSelfAdjoint A) (B : Op E) : ‖snap A * B‖ ≤ 2 * ‖A * B‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  rw [ContinuousLinearMap.mul_apply,mul_assoc]
  exact (snap_apply ha (B x)).trans
    (mul_le_mul_of_nonneg_left ((A*B).le_opNorm x) (by norm_num))

theorem snap_overlap {B : Op E} (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B) :
    ‖snap A * snap B‖ ≤ 4 * ‖A * B‖ := by
  have hh := snap_mul hb A
  rw [← norm_star (snap B * A),← norm_star (B*A),star_mul,star_mul,
    (snap_projection B).isSelfAdjoint.star_eq,ha.star_eq,hb.star_eq] at hh
  linarith only [snap_mul ha (snap B),hh]

variable [Fintype ι] {P : ι → Op E} {δ : ℝ}

/-- The sum of individually rounded projections, prior to normalization. -/
def aggregate (P : ι → Op E) : Op E := ∑ i, snap (P i)

theorem aggregate_self (P : ι → Op E) : IsSelfAdjoint (aggregate P) := by
  rw [IsSelfAdjoint,aggregate,star_sum]
  exact Finset.sum_congr rfl fun i _ => (snap_projection (P i)).isSelfAdjoint

omit [CompleteSpace E] in
private theorem off (hd : 0 ≤ δ) (hx : ∀ i j, i ≠ j → ‖P i * P j‖ ≤ δ) (i : ι) :
    ‖(∑ j, P j) * P i - P i * P i‖ ≤ (Fintype.card ι : ℝ) * δ := by
  classical
  rw [Finset.sum_mul,← Finset.sum_erase_add _ _ (Finset.mem_univ i),add_sub_cancel_right]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ Finset.univ.erase i, δ :=
      Finset.sum_le_sum fun j hj => hx j i (Finset.mem_erase.mp hj).1
    _ ≤ ∑ _ : ι, δ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => hd)
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

theorem snap_error (ha : ∀ i, IsSelfAdjoint (P i)) (ht : ∑ i, P i = 1)
    (hd : 0 ≤ δ) (hx : ∀ i j, i ≠ j → ‖P i * P j‖ ≤ δ) (i : ι) :
    ‖snap (P i) - P i‖ ≤ 2 * ((Fintype.card ι : ℝ) * δ) := by
  have hs := off hd hx i
  rw [ht,one_mul] at hs
  exact (snap_close (ha i)).trans (mul_le_mul_of_nonneg_left hs (by norm_num))

theorem aggregate_error (ha : ∀ i, IsSelfAdjoint (P i)) (ht : ∑ i, P i = 1)
    (hd : 0 ≤ δ) (hx : ∀ i j, i ≠ j → ‖P i * P j‖ ≤ δ) :
    ‖aggregate P - 1‖ ≤ 2 * (Fintype.card ι : ℝ)^2 * δ := by
  rw [aggregate,← ht,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : ι, 2 * ((Fintype.card ι : ℝ) * δ) :=
      Finset.sum_le_sum fun j _ => snap_error ha ht hd hx j
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring

theorem sector_error (ha : ∀ i, IsSelfAdjoint (P i))
    (hd : 0 ≤ δ) (hx : ∀ i j, i ≠ j → ‖P i * P j‖ ≤ δ) (i : ι) :
    ‖(aggregate P - 1) * snap (P i)‖ ≤ (Fintype.card ι : ℝ) * (4 * δ) := by
  have hg (j k : ι) (hne : j ≠ k) : ‖snap (P j) * snap (P k)‖ ≤ 4 * δ :=
    (snap_overlap (ha j) (ha k)).trans
      (mul_le_mul_of_nonneg_left (hx j k hne) (by norm_num))
  have h := off (P := fun i => snap (P i)) (by positivity : 0 ≤ 4 * δ) hg i
  have he : snap (P i) * snap (P i) = snap (P i) :=
    (snap_projection (P i)).isIdempotentElem
  rw [he] at h
  rw [sub_mul,one_mul]
  exact h

#print axioms snap_apply
#print axioms snap_overlap
#print axioms snap_error
#print axioms aggregate_error
#print axioms sector_error
end ADM.Slice.Accuracy.Round
