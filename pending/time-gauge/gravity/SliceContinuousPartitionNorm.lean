import SliceContinuousPartitionEstimate

/-! # Localization along the whole real spectrum forces vanishing -/
noncomputable section
namespace ADM.Slice.Partition
open Filter Set
open scoped Topology ContinuousFunctionalCalculus
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1300000

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup H] [NormedSpace ℂ H]
  {A : E →L[ℂ] E} {K : E →L[ℂ] H} {a b d t q C ε : ℝ} {f : ℝ → ℝ}

local instance : CStarAlgebra (E →L[ℂ] E) where

private theorem optimize {s z : ℝ} (hs : 0 ≤ s) (hε : 0 ≤ ε)
    (h : ∀ n : ℕ, z ≤ 2^n * (s/2^n + ε)^2) :
    z ≤ (9/2*s + ε)*ε := by
  rcases hε.eq_or_lt with he | he
  · subst ε
    rw [mul_zero]
    by_contra! hz
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (s^2/z) (show (1:ℝ)<2 by norm_num)
    have hu := (div_lt_iff₀ hz).mp hn
    have ht : (0:ℝ)<2^n := by positivity
    have hl : z ≤ s^2/2^n := (h n).trans_eq (by rw [add_zero]; field_simp)
    exact hu.not_ge (by simpa only [mul_comm z] using (le_div_iff₀ ht).mp hl)
  rcases le_total s ε with hlo | hhi
  · have hu := h 0
    rw [pow_zero,one_mul,div_one] at hu
    nlinarith only [hu,mul_le_mul_of_nonneg_left hlo hs,mul_nonneg hs he.le]
  obtain ⟨n,hn,ht⟩ := exists_nat_pow_near ((one_le_div he).mpr hhi)
    (show (1:ℝ)<2 by norm_num)
  have h₁ := (le_div_iff₀ he).mp hn
  have h₂ := (div_lt_iff₀ he).mp ht
  rw [pow_succ] at h₂
  have h₃ := mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂.le)
  have h₄ : (0:ℝ)<2^n := by positivity
  refine (h n).trans ?_
  apply le_of_mul_le_mul_right _ h₄
  rw [show 2^n * (s/2^n + ε)^2 * 2^n = (s+2^n*ε)^2 by field_simp]
  nlinarith only [h₃,mul_nonneg (sq_nonneg ε) h₄.le]

/-- Stability with uniform additive tolerance ε. The test only needs to
hold at spectral values, with no enumeration or eigenvector hypothesis. -/
theorem stable (ha : IsSelfAdjoint A) (hs : spectrum ℝ A ⊆ Icc a b)
    (hab : a ≤ b) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (h : ∀ t ∈ spectrum ℝ A, ∀ x, ‖K x‖ ≤ C * ‖A x - (t:ℂ) • x‖ + ε * ‖x‖) :
    ‖K‖^2 ≤ (9/2*(C*(b-a)) + ε)*ε :=
  optimize (mul_nonneg hC (sub_nonneg.mpr hab)) hε (dyadic ha hC h hs hab)

/-- Exact localization, including purely continuous spectral measures. -/
theorem spectral (ha : IsSelfAdjoint A) (hC : 0 ≤ C)
    (h : ∀ t ∈ spectrum ℝ A, ∀ x, ‖K x‖ ≤ C * ‖A x - (t:ℂ) • x‖) :
    K = 0 := by
  have hs : spectrum ℝ A ⊆ Icc (-‖A‖) ‖A‖ := by
    intro s hs
    have hv := IsometricContinuousFunctionalCalculus.norm_spectrum_le A hs ha
    rwa [Real.norm_eq_abs,abs_le] at hv
  have h₀ := stable (K:=K) ha hs (neg_le_self (norm_nonneg _)) hC (le_refl (0:ℝ))
    (fun t ht x => by rw [zero_mul,add_zero]; exact h t ht x)
  rw [mul_zero] at h₀
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h₀ (sq_nonneg _)))

/-- The interval form does not need the endpoints to be distinct. -/
theorem vanish (ha : IsSelfAdjoint A) (hs : spectrum ℝ A ⊆ Icc a b)
    (hC : 0 ≤ C)
    (h : ∀ t ∈ Icc a b, ∀ x, ‖K x‖ ≤ C * ‖A x - (t:ℂ) • x‖) :
    K = 0 :=
  spectral ha hC fun t ht => h t (hs ht)

#print axioms stable
#print axioms spectral
#print axioms vanish
end ADM.Slice.Partition
