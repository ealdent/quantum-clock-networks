import SliceBranchSharpBase

/-! # Localization of a vector by a continuous function of a self-adjoint operator -/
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

/-- On the real spectrum, the multiplier vanishes off an interval of width d. -/
def Local (A : E →L[ℂ] E) (f : ℝ → ℝ) (a d : ℝ) :=
  ∀ t ∈ spectrum ℝ A, f t ≠ 0 → t ∈ Icc a (a+d)

/-- The localized vector is an approximate eigenvector at every point of
its spectral interval. The function may be arbitrary off the spectrum. -/
theorem Local.error (hs : Local A f a d) (ha : IsSelfAdjoint A) (hf : Continuous f)
    (ht : t ∈ Icc a (a+d)) (x : E) :
    ‖A (cfc f A x) - (t:ℂ) • cfc f A x‖ ≤ d * ‖cfc f A x‖ := by
  obtain ⟨ht₁,ht₂⟩ := ht
  have hd : 0 ≤ d := by linarith only [ht₁,ht₂]
  let g (s : ℝ) := max (-d) (min d (s-t))
  have hg : Continuous g := by unfold g; fun_prop
  have hn : ‖cfc g A‖ ≤ d := by
    apply norm_cfc_le hd
    intro s _
    rw [Real.norm_eq_abs,abs_le]
    exact ⟨le_max_left _ _,max_le (by linarith only [hd]) (min_le_left _ _)⟩
  have he : cfc (fun s => g s * f s) A =
      cfc (fun s => s * f s - t * f s) A := by
    apply cfc_congr
    intro s h
    change g s * f s = s * f s - t * f s
    by_cases h₀ : f s = 0
    · simp [h₀]
    obtain ⟨h₁,h₂⟩ := hs s h h₀
    have e : g s = s-t := by
      rw [show g s = max (-d) (min d (s-t)) from rfl,
        min_eq_right (by linarith only [h₂,ht₁]),max_eq_right (by linarith only [h₁,ht₂])]
    rw [e,sub_mul]
  rw [cfc_mul _ _ A hg.continuousOn hf.continuousOn,
    cfc_sub (fun s => s * f s) (fun s => t * f s) A (continuous_id.mul hf).continuousOn
      (continuous_const.mul hf).continuousOn,
    cfc_mul (fun s : ℝ => s) f A continuous_id.continuousOn hf.continuousOn,cfc_id' ℝ A ha,
    cfc_const_mul t f A hf.continuousOn] at he
  have he' := congrArg (fun B : E →L[ℂ] E => B x) he
  simp only [ContinuousLinearMap.mul_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply] at he'
  rw [Complex.coe_smul,← he']
  exact ((cfc g A).le_opNorm _).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))

theorem Local.apply (hs : Local A f a d) (ha : IsSelfAdjoint A) (hf : Continuous f)
    (hC : 0 ≤ C)
    (h : ∀ t ∈ spectrum ℝ A, ∀ x, ‖K x‖ ≤ C * ‖A x - (t:ℂ) • x‖ + ε * ‖x‖)
    (x : E) :
    ‖K (cfc f A x)‖ ≤ (C*d+ε) * ‖cfc f A x‖ := by
  by_cases he : ∃ t ∈ spectrum ℝ A, f t ≠ 0
  · obtain ⟨t,ht,htf⟩ := he
    refine (h t ht (cfc f A x)).trans ?_
    rw [add_mul,mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left (hs.error ha hf (hs t ht htf) x) hC) le_rfl
  push Not at he
  have hz : cfc f A = 0 := by
    refine Eq.trans ?_ (cfc_const_zero ℝ A)
    exact cfc_congr he
  simp [hz]

#print axioms Local.error
#print axioms Local.apply
end ADM.Slice.Partition
