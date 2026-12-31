import SliceAverageForm

/-! # Energy contraction under short-time averaging -/
noncomputable section
namespace ADM.Slice.GroupLaw
open Filter Set MeasureTheory Pair
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1000000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {U : ℝ → Op E} {c δ : ℝ}

omit [CompleteSpace E] in
private theorem re_flip (v w : E) : (⟪v,w⟫_ℂ).re = (⟪w,v⟫_ℂ).re := by
  rw [← inner_conj_symm v w, Complex.conj_re]

omit [CompleteSpace E] in
theorem form_pair (hu : GroupLaw U) (c : ℝ) (y : ↥(domain U)) :
    form U c y = (⟪energy U y - (c:ℂ) • y.val, y.val⟫_ℂ).re := by
  have hn : (⟪y.val,y.val⟫_ℂ).re = ‖y.val‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) y.val
  rw [form, inner_sub_left, inner_smul_left, Complex.conj_ofReal, Complex.sub_re,
    Complex.re_ofReal_mul, hn, hu.symmetric]

omit [CompleteSpace E] in
theorem form_diff (hu : GroupLaw U) (c : ℝ) (x y : ↥(domain U)) :
    form U c (x-y) = form U c x + form U c y -
      2 * (⟪energy U y - (c:ℂ) • y.val, x.val⟫_ℂ).re := by
  have hn : ‖x.val-y.val‖^2 =
      ‖x.val‖^2 - 2 * (⟪x.val,y.val⟫_ℂ).re + ‖y.val‖^2 := norm_sub_sq (𝕜 := ℂ) _ _
  simp only [form, Submodule.coe_sub, map_sub, inner_sub_left, inner_sub_right,
    inner_smul_left, Complex.conj_ofReal, Complex.sub_re, Complex.re_ofReal_mul, hn]
  rw [hu.symmetric y x, re_flip y.val (energy U x), hu.symmetric x y,
    re_flip y.val x.val]
  ring

omit [CompleteSpace E] in
/-- A real supporting functional to the shifted quadratic energy at y.
Only its bounded dependence on the first vector is needed. -/
theorem form_support (hu : GroupLaw U) (hl : Lower U c) (x y : ↥(domain U)) :
    2 * (⟪energy U y - (c:ℂ) • y.val, x.val⟫_ℂ).re ≤ form U c x + form U c y := by
  have h : 0 ≤ form U c (x-y) := sub_nonneg.mpr (hl _)
  rw [hu.form_diff] at h
  exact sub_nonneg.mp h

/-- Integrating the supporting inequality along a unitary orbit yields a
bound for the mean without requiring general form-domain Bochner integration. -/
theorem avgForm_le (hu : GroupLaw U) (hl : Lower U c) (x : ↥(domain U)) (hδ : 0 < δ) :
    avgForm U c x.val δ ≤ form U c x := by
  rw [hu.avgForm_eq]
  let y := hu.avg x.val δ
  let v := energy U y - (c:ℂ) • y.val
  have h (s : ℝ) : 2 * (⟪v, U s x.val⟫_ℂ).re ≤ form U c x + form U c y := by
    obtain ⟨z,hz,he⟩ := hu.invariant x s
    have hf : form U c z = form U c x := by
      rw [form, form, hz, he, hu.inner, hu.avg_orbit_norm]
    rw [← hz, ← hf]
    exact hu.form_support hl z y
  have hc : Continuous (fun s => 2 * (⟪v, U s x.val⟫_ℂ).re) :=
    continuous_const.mul (Complex.continuous_re.comp
      (continuous_const.inner (hu.avg_orbit_cont x.val)))
  have hi := intervalIntegral.integral_mono_on (μ := volume) hδ.le (hc.intervalIntegrable 0 δ)
    (continuous_const.intervalIntegrable 0 δ) (fun s _ => h s)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul] at hi
  have hp : form U c y = δ⁻¹ * ∫ s in (0:ℝ)..δ, (⟪v, U s x.val⟫_ℂ).re :=
    (hu.form_pair c y).trans (hu.average_pair Complex.reCLM v x.val δ)
  have he : δ * form U c y = ∫ s in (0:ℝ)..δ, (⟪v,U s x.val⟫_ℂ).re := by
    rw [hp, mul_inv_cancel_left₀ hδ.ne']
  rw [← he] at hi
  apply le_of_mul_le_mul_left _ hδ
  change δ * form U c y ≤ δ * form U c x
  linarith

#print axioms form_support
#print axioms avgForm_le

end ADM.Slice.GroupLaw
