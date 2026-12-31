import SliceHarmonicClock

/-! # Short averages transfer a return cap without an initial energy moment -/
noncomputable section
namespace ADM.Slice.Confidence.Harmonic
open Filter Set Pair GroupLaw Resolve
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {U : ℝ → Op E} {v : E} {x : ↥(GroupLaw.domain U)} {B c δ ε T a b k C : ℝ}

open MeasureTheory
variable {τ t : ℝ}

private theorem average_inner (hu : GroupLaw U) (hτ : 0 < τ) (w : E)
    (h : ∀ r ∈ Ioc 0 τ, ‖⟪w,U r v⟫_ℂ‖ ≤ C) :
    ‖⟪w,orbitAverage U v τ⟫_ℂ‖ ≤ C := by
  let L := innerSL ℂ w
  change ‖L (orbitAverage U v τ)‖ ≤ C
  rw [orbitAverage,ContinuousLinearMap.map_smul_of_tower,
    ← L.intervalIntegral_comp_comm ((hu.avg_orbit_cont v).intervalIntegrable 0 τ),
    norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hτ]
  have hi : ‖∫ r in (0:ℝ)..τ, L (U r v)‖ ≤ C * |τ - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    rwa [uIoc_of_le hτ.le]
  rw [sub_zero,abs_of_pos hτ] at hi
  exact (mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hτ.le)).trans_eq
    (by rw [mul_comm C,inv_mul_cancel_left₀ hτ.ne'])

omit [CompleteSpace E] in
private theorem translate_inner (hu : GroupLaw U) (s t : ℝ) (v w : E) :
    ⟪U s v,U t w⟫_ℂ = ⟪v,U (t-s) w⟫_ℂ := by
  rw [← hu.inner s v (U (t-s) w),← ContinuousLinearMap.mul_apply,
    ← hu.add,add_sub_cancel]

/-- Every translated lag in the double average stays inside the original
window when a strip of width τ is removed at either end. -/
theorem average_window (hu : GroupLaw U) (hτ : 0 < τ)
    (h : ∀ r : ℝ, a < |r| → |r| < b → ‖⟪v,U r v⟫_ℂ‖ ≤ C)
    (ha : a + τ < |t|) (hb : |t| < b - τ) :
    ‖⟪orbitAverage U v τ,U t (orbitAverage U v τ)⟫_ℂ‖ ≤ C := by
  rw [norm_inner_symm (𝕜 := ℂ)]
  apply average_inner hu hτ
  intro r hr
  rw [translate_inner hu,norm_inner_symm (𝕜 := ℂ)]
  apply average_inner hu hτ
  intro s hs
  rw [translate_inner hu]
  have hsr : |s-r| ≤ τ := abs_le.mpr ⟨by linarith [hr.2,hs.1],by linarith [hr.1,hs.2]⟩
  apply h
  · have h' := abs_sub_le t (s-(r-t)) 0
    rw [sub_zero,sub_zero,show t - (s-(r-t)) = -(s-r) by ring,abs_neg] at h'
    linarith only [ha,h',hsr]
  · rw [show s-(r-t) = t+(s-r) by ring]
    exact (abs_add_le t (s-r)).trans_lt (by linarith only [hb,hsr])

/-- Explicit state-dependent factor, finite even if the original vector
does not have a finite first moment. Only finite orbit averages occur. -/
def smoothedReturn (U : ℝ → Op E) (c : ℝ) (v : E) (τ k : ℝ) : ℝ :=
  ‖orbitAverage U v τ‖^2 * Real.exp (-(k*(avgForm U c v τ / ‖orbitAverage U v τ‖^2)))

theorem Estimate.smoothed (he : Estimate (a+τ) (b-τ) k) (hu : GroupLaw U)
    (hl : Lower U c) (hτ : 0 < τ) (hC : 0 ≤ C)
    (h : ∀ r : ℝ, a < |r| → |r| < b → ‖⟪v,U r v⟫_ℂ‖ ≤ C) :
    smoothedReturn U c v τ k ≤ C := by
  unfold smoothedReturn
  by_cases hn : ‖orbitAverage U v τ‖ = 0
  · simpa only [hn,zero_pow (by decide : 2 ≠ 0),zero_mul] using hC
  have hx : ‖(normalized hu v τ).val‖ = 1 := by
    change ‖(‖orbitAverage U v τ‖ : ℂ)⁻¹ • orbitAverage U v τ‖ = 1
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_norm,inv_mul_cancel₀ hn]
  have hE := normalized_form hu v c τ
  rw [form,hx,one_pow,mul_one] at hE
  rw [← hE,mul_comm,← le_div_iff₀ (sq_pos_of_ne_zero hn)]
  apply he.domain hu hl hx _ (by positivity)
  intro t ha hb
  have hh := average_window hu hτ h ha hb
  change ‖⟪(‖orbitAverage U v τ‖ : ℂ)⁻¹ • orbitAverage U v τ,
    U t ((‖orbitAverage U v τ‖ : ℂ)⁻¹ • orbitAverage U v τ)⟫_ℂ‖ ≤ _
  rw [map_smul,inner_smul_left,inner_smul_right,norm_mul,norm_mul,
    RCLike.norm_conj,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_norm,
    ← mul_assoc,← sq,inv_pow,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hh (by positivity)

#print axioms average_window
#print axioms Estimate.smoothed
end ADM.Slice.Confidence.Harmonic
