import SliceEnergy

/-! # A semibounded energy cannot give a nonzero commuting rate -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open MeasureTheory Pair
open scoped Real
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {U Z : ℝ → Op E} {Y V : Op E} {t r a : ℝ}
  {x w : E}

theorem EvolvesAt.hermitian (hu : EvolvesAt U t) (hy : IsSelfAdjoint Y)
    (hi : ∀ s, U s * Z s = Y * U s) : IsSelfAdjoint (Z t) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro x y
  change ⟪Z t x,y⟫_ℂ = ⟪x,Z t y⟫_ℂ
  rw [← hu.inner,← hu.inner x (Z t y),← ContinuousLinearMap.mul_apply,
    ← ContinuousLinearMap.mul_apply (U t) (Z t),hi t,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply]
  exact hy.isSymmetric _ _

omit [CompleteSpace E] in
theorem Attains.scale {e : ℝ} (hx : ‖x‖ ≠ 0) (hw : HasDerivAt (fun s => U s x) w t)
    (he : -(⟪U t x,w⟫_ℂ).im = e * ‖x‖^2) : Attains U t e := by
  refine ⟨((‖x‖⁻¹:ℝ):ℂ) • x,((‖x‖⁻¹:ℝ):ℂ) • w,?_,?_,?_⟩
  · rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_cancel₀ hx]
  · simp only [map_smul]
    exact hw.fun_const_smul _
  · rw [map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal]
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    rw [← mul_neg,← mul_neg,he]
    field_simp

/-- Nonzero motion commuting with its instantaneous rate forces every
real value of the energy expectation, even if the generator is unbounded. -/
theorem EvolvesAt.unrestricted (hu : EvolvesAt U t) (hy : IsSelfAdjoint Y)
    (hi : ∀ s, U s * Z s = Y * U s) (hd : HasDerivAt Z V t)
    (hv : IsSelfAdjoint V) (hc : Commute (Z t) V) (hne : V ≠ 0) (e : ℝ) :
    Attains U t e := by
  obtain ⟨x,w,hw,hx⟩ := hu.detect hv hne
  have hn : ‖x‖ ≠ 0 := by
    intro h
    rw [norm_eq_zero.mp h,inner_zero_left,Complex.zero_re] at hx
    exact hx rfl
  let a := (e * ‖x‖^2 + (⟪U t x,w⟫_ℂ).im) / (⟪x,V x⟫_ℂ).re
  have hz := hu.hermitian hy hi
  apply Attains.scale _ (kick_domain hu.joint hw hi hd hc a)
  · rw [kick_energy hu hy hi,kick_norm a hz,show a * (⟪x,V x⟫_ℂ).re = _ from
      div_mul_cancel₀ _ hx]
    ring
  · rwa [kick_norm a hz]
#print axioms EvolvesAt.hermitian
#print axioms Attains.scale
#print axioms EvolvesAt.unrestricted

end ADM.Slice
