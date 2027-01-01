import SliceAccuracyRoundUniform

/-! # Scalar tests for the dependence on the number of outcomes -/
noncomputable section
namespace ADM.Slice.Accuracy.Round
open Pair
open scoped InnerProductSpace
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 1350000

variable {ι : Type} [Fintype ι] [DecidableEq ι] {t : ℝ}

/-- Add uniform classical noise t at each outcome of the point measure at a. -/
def share (a : ι) (t : ℝ) (i : ι) :=
  t + if i = a then 1 - (Fintype.card ι : ℝ)*t else 0

def noisy (a : ι) (t : ℝ) (i : ι) : Op ℂ :=
  (share a t i : ℂ) • (1 : Op ℂ)

private theorem share_bounds (a : ι) (ht : 0 ≤ t) (hs : (Fintype.card ι : ℝ)*t ≤ 1)
    (i : ι) : 0 ≤ share a t i ∧ share a t i ≤ 1 - ((Fintype.card ι : ℝ)-1)*t := by
  unfold share
  split <;> constructor <;> linarith only [ht,hs]

theorem noisy_self (a : ι) (t : ℝ) (i : ι) : IsSelfAdjoint (noisy a t i) := by
  rw [IsSelfAdjoint,noisy,star_smul,Complex.star_def,Complex.conj_ofReal,star_one]

theorem noisy_positive (a : ι) (ht : 0 ≤ t) (hs : (Fintype.card ι : ℝ)*t ≤ 1)
    (i : ι) (x : ℂ) : 0 ≤ (⟪x,noisy a t i x⟫_ℂ).re := by
  rw [noisy,ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,inner_smul_right,
    Complex.re_ofReal_mul]
  have h : (⟪x,x⟫_ℂ).re = ‖x‖^2 := by
    simpa only [RCLike.re_to_complex] using inner_self_eq_norm_sq (𝕜:=ℂ) x
  rw [h]
  exact mul_nonneg (share_bounds a ht hs i).1 (sq_nonneg _)

theorem noisy_total (a : ι) (t : ℝ) : ∑ i, noisy a t i = 1 := by
  have hw : ∑ i, share a t i = 1 := by
    simp only [share,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    ring
  unfold noisy
  rw [← Finset.sum_smul,← Complex.ofReal_sum,hw,Complex.ofReal_one,one_smul]

private theorem noisy_norm (a : ι) (ht : 0 ≤ t) (hs : (Fintype.card ι : ℝ)*t ≤ 1)
    (i : ι) : ‖noisy a t i‖ = share a t i := by
  rw [noisy,norm_smul,Complex.norm_real,Real.norm_of_nonneg (share_bounds a ht hs i).1,
    norm_one,mul_one]

theorem noisy_overlap (a : ι) (ht : 0 ≤ t) (hs : (Fintype.card ι : ℝ)*t ≤ 1)
    (i j : ι) (hne : i ≠ j) :
    ‖noisy a t i * noisy a t j‖ ≤ t*(1 - ((Fintype.card ι : ℝ)-1)*t) := by
  refine (norm_mul_le _ _).trans ?_
  rw [noisy_norm a ht hs,noisy_norm a ht hs]
  by_cases he : i = a
  · have hj : j ≠ a := fun h => hne (he.trans h.symm)
    rw [show share a t j = t by simp [share,hj],mul_comm]
    exact mul_le_mul_of_nonneg_left (share_bounds a ht hs i).2 ht
  · rw [show share a t i = t by simp [share,he]]
    exact mul_le_mul_of_nonneg_left (share_bounds a ht hs j).2 ht

/-- The lower bound needs only a normalized family of idempotents. -/
theorem noisy_distance (a : ι) (ht : 0 ≤ t) (hs : (Fintype.card ι : ℝ)*t ≤ 1)
    (Q : ι → Op ℂ) (hQ : ∑ i, Q i = 1) (hi : ∀ i, Q i * Q i = Q i) :
    ∃ i, ((Fintype.card ι : ℝ)-1)*t ≤ ‖Q i - noisy a t i‖ := by
  have he : ∃ i, Q i ≠ 0 := by
    by_contra! h
    simp [h] at hQ
  obtain ⟨i,hi'⟩ := he
  have hn : 1 ≤ ‖Q i‖ := by
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hi')
    rw [mul_one]
    simpa only [hi i] using norm_mul_le (Q i) (Q i)
  refine ⟨i,le_trans ?_ (norm_sub_norm_le _ _)⟩
  rw [noisy_norm a ht hs]
  linarith only [hn,(share_bounds a ht hs i).2]

/-- Even at arbitrarily small positive tolerances t, a linear dependence on
the number of outcomes is necessary in the worst case. -/
theorem rate_barrier (a : ι) (ht : 0 ≤ t) (hs : (Fintype.card ι : ℝ)*t ≤ 1) :
    ∃ P : ι → Op ℂ, (∀ i, IsSelfAdjoint (P i)) ∧
      (∀ i x, 0 ≤ (⟪x,P i x⟫_ℂ).re) ∧ (∑ i, P i = 1) ∧
      (∀ i j, i ≠ j → ‖P i * P j‖ ≤ t) ∧
      ∀ Q : ι → Op ℂ, (∑ i, Q i = 1) → (∀ i, Q i * Q i = Q i) →
        ∃ i, ((Fintype.card ι : ℝ)-1)*t ≤ ‖Q i - P i‖ := by
  refine ⟨noisy a t,noisy_self a t,noisy_positive a ht hs,noisy_total a t,?_,
    noisy_distance a ht hs⟩
  intro i j h
  have hn : (1:ℝ) ≤ Fintype.card ι := by
    exact_mod_cast (show 1 ≤ Fintype.card ι from Fintype.card_pos_iff.mpr ⟨a⟩)
  exact (noisy_overlap a ht hs i j h).trans
    (mul_le_of_le_one_right ht (sub_le_self _ (mul_nonneg (sub_nonneg.mpr hn) ht)))

/-- At overlap 1/N² every sharp partition can still be at distance 1−1/N
or greater in some outcome, already in dimension one. -/
theorem threshold_barrier (a : ι) :
    ∃ P : ι → Op ℂ, (∀ i, IsSelfAdjoint (P i)) ∧
      (∀ i x, 0 ≤ (⟪x,P i x⟫_ℂ).re) ∧ (∑ i, P i = 1) ∧
      (∀ i j, i ≠ j → ‖P i * P j‖ ≤ 1 / (Fintype.card ι : ℝ)^2) ∧
      ∀ Q : ι → Op ℂ, (∑ i, Q i = 1) → (∀ i, Q i * Q i = Q i) →
        ∃ i, 1 - 1 / (Fintype.card ι : ℝ) ≤ ‖Q i - P i‖ := by
  let n := (Fintype.card ι : ℝ)
  have hn : 0 < n := by
    unfold n
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨a⟩)
  have ht : 0 ≤ 1 / n := by positivity
  have hs : (Fintype.card ι : ℝ)*(1/n) ≤ 1 := by
    change n*(1/n) ≤ 1
    rw [one_div,mul_inv_cancel₀ hn.ne']
  refine ⟨noisy a (1/n),noisy_self a _,noisy_positive a ht hs,noisy_total a _,?_,?_⟩
  · intro i j h
    refine (noisy_overlap a ht hs i j h).trans_eq ?_
    change 1/n * (1 - (n-1)*(1/n)) = 1/n^2
    field_simp
    ring
  · intro Q hQ hi
    obtain ⟨i,h⟩ := noisy_distance a ht hs Q hQ hi
    refine ⟨i,le_trans (le_of_eq ?_) h⟩
    change 1-1/n = (n-1)*(1/n)
    field_simp

#print axioms noisy_distance
#print axioms rate_barrier
#print axioms threshold_barrier
end ADM.Slice.Accuracy.Round
