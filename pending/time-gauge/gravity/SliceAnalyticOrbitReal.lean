import SliceAnalyticOrbitResponse

/-! # Reflection of an entire Hilbert-space orbit across the real midpoint -/
noncomputable section
namespace ADM.Slice.GroupLaw
open Filter Set Pair
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1000000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {U : ℝ → Op E} {y : ℂ → E}

private theorem real_axis_deriv (hd : Differentiable ℂ y) (r : ℝ) :
    HasDerivAt (fun t : ℝ => y (t:ℂ)) (deriv y r) r := by
  have hr : HasDerivAt (fun t : ℝ => (t:ℂ)) (1:ℂ) r := Complex.ofRealCLM.hasDerivAt
  simpa only [Function.comp_def,one_smul] using (hd (r:ℂ)).hasDerivAt.scomp r hr

/-- The orbit derivative has the same symmetry as minus the energy. -/
theorem analytic_symmetric (hu : GroupLaw U) (hd : Differentiable ℂ y)
    (hshift : ∀ z : ℂ, ∀ t : ℝ, y (z + t*Complex.I) = U t (y z)) (z w : ℂ) :
    ⟪deriv y z,y w⟫_ℂ = ⟪y z,deriv y w⟫_ℂ := by
  obtain ⟨x,hx,hex⟩ := analytic_energy hd hshift z
  obtain ⟨v,hv,hev⟩ := analytic_energy hd hshift w
  simpa only [hx,hv,hex,hev,inner_neg_left,inner_neg_right,neg_inj] using hu.symmetric x v

/-- Real translations can be transferred between the two slots. -/
theorem response_add (hu : GroupLaw U) (hd : Differentiable ℂ y)
    (hshift : ∀ z : ℂ, ∀ t : ℝ, y (z + t*Complex.I) = U t (y z)) (r s : ℝ) :
    response y ((r+s:ℝ):ℂ) = ⟪y (r:ℂ),y (s:ℂ)⟫_ℂ := by
  let f (t : ℝ) := ⟪y (t:ℂ),y ((r+s-t : ℝ):ℂ)⟫_ℂ
  have hh (t : ℝ) : HasDerivAt f 0 t := by
    have h₁ := real_axis_deriv hd t
    have h₂ : HasDerivAt (fun a : ℝ => y ((r+s-a:ℝ):ℂ)) (-deriv y (r+s-t:ℝ)) t := by
      have hs := (hasDerivAt_id' t).const_sub (r+s)
      simpa only [Function.comp_def,neg_one_smul] using
        (real_axis_deriv hd (r+s-t)).scomp t hs
    have h := h₁.inner ℂ h₂
    rw [inner_neg_right,hu.analytic_symmetric hd hshift,neg_add_cancel] at h
    exact h
  have hh' := is_const_of_deriv_eq_zero (fun t => (hh t).differentiableAt)
    (fun t => (hh t).deriv) 0 r
  simpa only [f,sub_zero,Complex.ofReal_zero,add_sub_cancel_left,response] using hh'

theorem response_twice_re (hu : GroupLaw U) (hd : Differentiable ℂ y)
    (hshift : ∀ z : ℂ, ∀ t : ℝ, y (z + t*Complex.I) = U t (y z)) (r : ℝ) :
    (response y ((2*r:ℝ):ℂ)).re = ‖y (r:ℂ)‖^2 := by
  rw [two_mul,hu.response_add hd hshift]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) _

/-- Each real exponential tilt has a nonnegative centered second difference. -/
theorem response_midpoint (hu : GroupLaw U) (hd : Differentiable ℂ y)
    (hshift : ∀ z : ℂ, ∀ t : ℝ, y (z + t*Complex.I) = U t (y z))
    (hn : ‖y 0‖ = 1) (e r : ℝ) :
    2 * (Real.exp (r*e) * (response y (r:ℂ)).re) ≤
      1 + Real.exp (2*r*e) * (response y ((2*r:ℝ):ℂ)).re := by
  have h : (response y (r:ℂ)).re ≤ ‖y (r:ℂ)‖ := by
    refine (Complex.re_le_norm _).trans ((norm_inner_le_norm (y 0) (y (r:ℂ))).trans_eq ?_)
    rw [hn,one_mul]
  rw [hu.response_twice_re hd hshift,show 2*r*e=r*e+r*e by ring,Real.exp_add]
  linarith only [mul_le_mul_of_nonneg_left h (Real.exp_pos (r*e)).le,
    sq_nonneg (Real.exp (r*e)*‖y (r:ℂ)‖ - 1)]

#print axioms response_add
#print axioms response_midpoint
end ADM.Slice.GroupLaw
