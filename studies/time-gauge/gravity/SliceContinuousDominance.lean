import SliceContinuousDominanceEnds

/-! # Linear control of three positive coefficients with a common right argument -/
noncomputable section
namespace ADM.Slice.Dominance
open Pair Filter Set
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1300000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {A B T U V Y H₀ H₁ H₂ : Op E} {a b : ℝ}

/-- A square in the form of Y controls the mixed term AY+YA. -/
private theorem mixed (h₀ : 0 < a) (ha : IsSelfAdjoint A)
    (hy : Pos Y) (hh : Pos H₁) (he : A*Y+Y*A = H₁)
    {s : ℝ} (hs : 0 ≤ s) (hb : ‖Y‖ ≤ s/a^2) (hu : ‖A*Y*A‖ ≤ s) :
    ‖H₁‖ ≤ 2*s/a := by
  apply hh.norm_le (by positivity)
  intro x
  have ax : a^2 * (⟪x,Y x⟫_ℂ).re ≤ s * ‖x‖^2 := by
    have hl := (inner_le Y x x).trans
      (mul_le_mul_of_nonneg_right hb (mul_self_nonneg _))
    calc
      _ ≤ a^2 * (s/a^2 * (‖x‖ * ‖x‖)) := mul_le_mul_of_nonneg_left hl (sq_nonneg _)
      _ = _ := by field_simp
  have ay : (⟪A x,Y (A x)⟫_ℂ).re ≤ s * ‖x‖^2 := by
    have e : ⟪A x,Y (A x)⟫_ℂ = ⟪x,(A*Y*A) x⟫_ℂ := ha.isSymmetric _ _
    rw [e,pow_two]
    exact (inner_le _ _ _).trans (mul_le_mul_of_nonneg_right hu (mul_self_nonneg _))
  have e : ⟪A x,Y x⟫_ℂ = ⟪x,A (Y x)⟫_ℂ := ha.isSymmetric _ _
  have hp := hy.nonneg ((a:ℂ) • x - A x)
  rw [map_sub,map_smul,inner_sub_left,inner_sub_right,inner_sub_right,
    inner_smul_left,inner_smul_right,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    e,Complex.sub_re,Complex.sub_re,Complex.sub_re] at hp
  simp only [Complex.re_ofReal_mul] at hp
  rw [← he,ContinuousLinearMap.add_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply,inner_add_right,Complex.add_re,div_mul_eq_mul_div,
    le_div_iff₀ h₀]
  linarith only [hp,ax,ay]

/-- Absorb H₁ into the two positive endpoints through the inverse of
the Lyapunov map Y ↦ AY + YA. -/
theorem coefficients (h₀ : 0 < a) (h₁ : a ≤ 1) (ha : IsSelfAdjoint A)
    (hs : spectrum ℝ A ⊆ Icc a 1) (h0 : Pos H₀) (h1 : Pos H₁) (h2 : Pos H₂)
    {S : Op E} (he : S = H₀*A^2 + H₁*A + H₂) :
    ‖H₀‖ ≤ ‖S‖/a^2 ∧ ‖H₁‖ ≤ 2*‖S‖/a ∧ ‖H₂‖ ≤ ‖S‖/a := by
  obtain ⟨Y,hy,heq⟩ := solve h₀ h₁ ha hs h1
  have hex : S = (H₀+Y)*A^2 + (H₂+A*Y*A) := by
    rw [he,← heq,pow_two,add_mul,add_mul]
    simp only [mul_assoc]
    abel
  obtain ⟨hl,hm,hr⟩ := endpoints h₀ h₁ ha hs (h0.add hy) (h2.add (hy.sandwich ha)) hex
  have hb : ‖Y‖ ≤ ‖S‖/a^2 := (hy.left_le h0).trans (by rw [add_comm]; exact hl)
  have hu : ‖A*Y*A‖ ≤ ‖S‖ := by
    rw [mul_add,add_mul,add_comm] at hm
    exact ((hy.sandwich ha).left_le (h0.sandwich ha)).trans hm
  exact ⟨(h0.left_le hy).trans hl,mixed h₀ ha hy h1 heq (norm_nonneg S) hb hu,
    (h2.left_le (hy.sandwich ha)).trans hr⟩

/-- A dimension-independent linear estimate, without commutation between
the coefficients, or between any coefficient and A. -/
theorem bound (h₀ : 0 < a) (h₁ : a ≤ 1) (ha : IsSelfAdjoint A)
    (hs : spectrum ℝ A ⊆ Icc a 1)
    (h0 : IsSelfAdjoint H₀) (p0 : ∀ x, 0 ≤ (⟪x,H₀ x⟫_ℂ).re)
    (h1 : IsSelfAdjoint H₁) (p1 : ∀ x, 0 ≤ (⟪x,H₁ x⟫_ℂ).re)
    (h2 : IsSelfAdjoint H₂) (p2 : ∀ x, 0 ≤ (⟪x,H₂ x⟫_ℂ).re) :
    ‖H₀‖ ≤ ‖H₀*A^2 + H₁*A + H₂‖/a^2 ∧
    ‖H₁‖ ≤ 2*‖H₀*A^2 + H₁*A + H₂‖/a ∧
    ‖H₂‖ ≤ ‖H₀*A^2 + H₁*A + H₂‖/a :=
  coefficients h₀ h₁ ha hs ⟨h0,p0⟩ ⟨h1,p1⟩ ⟨h2,p2⟩ rfl

#print axioms mixed
#print axioms coefficients
#print axioms bound
end ADM.Slice.Dominance
