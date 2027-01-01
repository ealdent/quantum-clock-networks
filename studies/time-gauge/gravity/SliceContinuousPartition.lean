import SliceContinuousPartitionRoot

/-! # Continuous spectral localization for positive operator-valued measurements -/
noncomputable section
namespace ADM.Slice.Partition
open Filter Set
open scoped Topology ContinuousFunctionalCalculus
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1300000

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup H] [NormedSpace ℂ H]
  {A : E →L[ℂ] E} {K : E →L[ℂ] E} {a b d t q C ε : ℝ} {f : ℝ → ℝ}

local instance : CStarAlgebra (E →L[ℂ] E) where

open scoped InnerProductSpace

/-- A quadratic inequality at each spectral value gives an operator norm
bound on the entire positive effect. -/
theorem form_stable (ha : IsSelfAdjoint A) (hs : spectrum ℝ A ⊆ Icc a b)
    (hab : a ≤ b) (hk : IsSelfAdjoint K) (hp : ∀ x, 0 ≤ (⟪x,K x⟫_ℂ).re)
    (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (h : ∀ t ∈ spectrum ℝ A, ∀ x, (⟪x,K x⟫_ℂ).re ≤
      C * ‖A x - (t:ℂ) • x‖^2 + ε * ‖x‖^2) :
    ‖K‖ ≤ (9/2 * (Real.sqrt C * (b-a)) + Real.sqrt ε) * Real.sqrt ε := by
  obtain ⟨B,_,_,hb,hn⟩ := square_root hk hp
  refine hn.trans (stable ha hs hab (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) ?_)
  intro t ht x
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [hb]
  refine (h t ht x).trans ?_
  rw [add_sq,mul_pow,mul_pow,Real.sq_sqrt hC,Real.sq_sqrt hε]
  exact add_le_add (le_add_of_nonneg_right (by positivity)) le_rfl

theorem form (ha : IsSelfAdjoint A) (hs : spectrum ℝ A ⊆ Icc a b) (hab : a ≤ b)
    (hk : IsSelfAdjoint K) (hp : ∀ x, 0 ≤ (⟪x,K x⟫_ℂ).re)
    (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (h : ∀ t ∈ Icc a b, ∀ x, (⟪x,K x⟫_ℂ).re ≤
      C * ‖A x - (t:ℂ) • x‖^2 + ε * ‖x‖^2) :
    ‖K‖ ≤ 5 * (Real.sqrt C * (b-a) + Real.sqrt ε) * Real.sqrt ε := by
  refine (form_stable ha hs hab hk hp hC hε fun t ht => h t (hs ht)).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  linarith only [Real.sqrt_nonneg ε, mul_nonneg (Real.sqrt_nonneg C) (sub_nonneg.mpr hab)]

theorem form_spectral (ha : IsSelfAdjoint A)
    (hk : IsSelfAdjoint K) (hp : ∀ x, 0 ≤ (⟪x,K x⟫_ℂ).re) (hC : 0 ≤ C)
    (h : ∀ t ∈ spectrum ℝ A, ∀ x,
      (⟪x,K x⟫_ℂ).re ≤ C * ‖A x - (t:ℂ) • x‖^2) :
    K = 0 := by
  obtain ⟨B,_,he,hb,_⟩ := square_root hk hp
  have hz : B = 0 := by
    apply spectral ha (Real.sqrt_nonneg C)
    intro t ht x
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [hb,mul_pow,Real.sq_sqrt hC]
    exact h t ht x
  rw [← he,hz,mul_zero]

theorem form_vanish (ha : IsSelfAdjoint A) (hs : spectrum ℝ A ⊆ Icc a b)
    (hk : IsSelfAdjoint K) (hp : ∀ x, 0 ≤ (⟪x,K x⟫_ℂ).re) (hC : 0 ≤ C)
    (h : ∀ t ∈ Icc a b, ∀ x,
      (⟪x,K x⟫_ℂ).re ≤ C * ‖A x - (t:ℂ) • x‖^2) :
    K = 0 :=
  form_spectral ha hk hp hC fun t ht => h t (hs ht)

#print axioms form_stable
#print axioms form
#print axioms form_spectral
#print axioms form_vanish
end ADM.Slice.Partition
