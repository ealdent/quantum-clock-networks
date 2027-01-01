import SliceAnalyticOrbit

/-! # Analytic return estimates relative to any lower energy bound -/
noncomputable section
namespace ADM.Slice.GroupLaw
open Filter Set Pair
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1000000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {U : ℝ → Op E} {y : ℂ → E}

variable {c : ℝ}

/-- Remove the energy origin c. On the physical time axis this changes
only the overall phase of the return amplitude. -/
def compensated (c : ℝ) (y : ℂ → E) (z : ℂ) : ℂ :=
  Complex.exp ((c:ℂ)*z) * response y z

theorem compensated_diff (c : ℝ) (hd : Differentiable ℂ y) :
    DiffContOnCl ℂ (compensated c y) {z | 0 < z.re} := by
  apply Differentiable.diffContOnCl
  have he : Differentiable ℂ (fun z : ℂ => Complex.exp ((c:ℂ)*z)) := by fun_prop
  exact he.mul (response_differentiable hd)

theorem compensated_zero (c : ℝ) (hn : ‖y 0‖ = 1) : compensated c y 0 = 1 := by
  simp [compensated,response_zero hn]

theorem compensated_abs (c : ℝ) (y : ℂ → E) (z : ℂ) :
    ‖compensated c y z‖ = Real.exp (c*z.re) * ‖response y z‖ := by
  rw [compensated,norm_mul,Complex.norm_exp,Complex.re_ofReal_mul]

theorem compensated_boundary (c : ℝ)
    (hshift : ∀ z : ℂ, ∀ t : ℝ, y (z + t*Complex.I) = U t (y z)) (t : ℝ) :
    ‖compensated c y (t*Complex.I)‖ = ‖⟪y 0,U t (y 0)⟫_ℂ‖ := by
  rw [compensated_abs,response_boundary hshift]
  simp

/-- The derivative of the tilted squared norm is nonpositive precisely
by testing the energy inequality on the analytic orbit vector itself. -/
theorem analytic_floor_antitone (hl : Lower U c) (hd : Differentiable ℂ y)
    (hshift : ∀ z : ℂ, ∀ t : ℝ, y (z + t*Complex.I) = U t (y z)) :
    Antitone (fun r : ℝ => Real.exp (c*r) * ‖y (r:ℂ)‖) := by
  have hd' (r : ℝ) : HasDerivAt (fun t : ℝ => Real.exp (2*c*t) * ‖y (t:ℂ)‖^2)
      (2 * Real.exp (2*c*r) * (c * ‖y (r:ℂ)‖^2 + (⟪y (r:ℂ),deriv y r⟫_ℂ).re)) r := by
    apply ((((hasDerivAt_id' r).const_mul (2*c)).exp).mul
      (analytic_norm_sq_deriv hd r)).congr_deriv
    ring
  have hm : Antitone (fun r : ℝ => Real.exp (2*c*r) * ‖y (r:ℂ)‖^2) := by
    refine antitone_of_deriv_nonpos (fun r => (hd' r).differentiableAt) ?_
    intro r
    obtain ⟨w,hw,he⟩ := analytic_energy hd hshift (r:ℂ)
    have hh := hl w
    rw [hw,he,inner_neg_right,Complex.neg_re] at hh
    rw [(hd' r).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith only [hh])
  intro r s h
  refine (pow_le_pow_iff_left₀ (by positivity) (by positivity)
    (by decide : (2:ℕ) ≠ 0)).mp ?_
  rw [mul_pow,mul_pow,← Real.exp_nat_mul,← Real.exp_nat_mul]
  simpa only [Nat.cast_ofNat,← mul_assoc] using hm h

theorem analytic_floor_norm (hu : GroupLaw U) (hl : Lower U c) (hd : Differentiable ℂ y)
    (hshift : ∀ z : ℂ, ∀ t : ℝ, y (z + t*Complex.I) = U t (y z))
    {z : ℂ} (hz : 0 ≤ z.re) : Real.exp (c*z.re) * ‖y z‖ ≤ ‖y 0‖ := by
  rw [hu.analytic_norm_re hshift z]
  simpa only [mul_zero,Real.exp_zero,one_mul,Complex.ofReal_zero] using
    analytic_floor_antitone hl hd hshift hz

theorem compensated_norm (hu : GroupLaw U) (hl : Lower U c) (hd : Differentiable ℂ y)
    (hshift : ∀ z : ℂ, ∀ t : ℝ, y (z + t*Complex.I) = U t (y z)) (hn : ‖y 0‖ = 1)
    {z : ℂ} (hz : 0 ≤ z.re) : ‖compensated c y z‖ ≤ 1 := by
  rw [compensated_abs]
  refine le_trans ?_ ((hu.analytic_floor_norm hl hd hshift hz).trans_eq hn)
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  exact (norm_inner_le_norm (y 0) (y z)).trans_eq (by rw [hn,one_mul])

theorem compensated_lower (hu : GroupLaw U) (c : ℝ) (hd : Differentiable ℂ y)
    (hshift : ∀ z : ℂ, ∀ t : ℝ, y (z + t*Complex.I) = U t (y z))
    (hn : ‖y 0‖ = 1) (x : ↥(domain U)) (hx : x.val = y 0) {r : ℝ} (hr : 0 ≤ r) :
    Real.exp (-r * ((⟪x.val,energy U x⟫_ℂ).re - c)) ≤ ‖compensated c y (r:ℂ)‖ := by
  rw [compensated_abs,Complex.ofReal_re]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hu.response_lower hd hshift hn x hx hr)
    (Real.exp_pos (c*r)).le)
  rw [← Real.exp_add]
  exact le_of_eq (congrArg Real.exp (by ring))

#print axioms compensated_diff
#print axioms compensated_zero
#print axioms compensated_boundary
#print axioms analytic_floor_antitone
#print axioms compensated_norm
#print axioms compensated_lower
end ADM.Slice.GroupLaw
