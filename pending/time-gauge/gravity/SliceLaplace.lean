import SliceLaplaceIntegral

/-! # A positive real-axis lower bound controlled by mean energy -/
noncomputable section
namespace ADM.Slice.Hardy
open Filter MeasureTheory GroupLaw
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1200000

variable (x : ↥(domain flow))

theorem laplace_real {r : ℝ} (hr : 0 ≤ r) :
    Integrable (fun k : ℝ => Real.exp (-r*k) * spectralMass x k) volume ∧
    (laplace x r).re = ∫ k : ℝ, Real.exp (-r*k) * spectralMass x k := by
  have hi := laplace_integrable x (z := r) hr
  have he : (fun k : ℝ => (laplaceKernel x r k).re) =
      fun k : ℝ => Real.exp (-r*k) * spectralMass x k := by
    funext k
    rw [laplaceKernel,← Complex.ofReal_neg,← Complex.ofReal_mul,← Complex.ofReal_exp,
      ← Complex.ofReal_mul,Complex.ofReal_re]
  rw [← he]
  exact ⟨hi.re,(integral_re hi).symm⟩

/-- The supporting line at the mean integrates to the exponential of the
mean. Only the first moment and normalization enter. -/
theorem laplace_lower_re (hn : ‖x.val‖ = 1) {r : ℝ} (hr : 0 ≤ r) :
    Real.exp (-r * (⟪x.val,energy flow x⟫_ℂ).re) ≤ (laplace x r).re := by
  let E := (⟪x.val,energy flow x⟫_ℂ).re
  obtain ⟨h₀,h₁⟩ := spectralMass_integral x
  obtain ⟨h₂,h₃⟩ := spectralMass_energy x
  obtain ⟨h₄,h₅⟩ := laplace_real x hr
  rw [hn,one_pow] at h₁
  have ha := h₀.const_mul (Real.exp (-r*E) * (1+r*E))
  have hb := h₂.const_mul (Real.exp (-r*E) * r)
  have hi : (∫ k : ℝ, (Real.exp (-r*E) * (1+r*E) * spectralMass x k -
      Real.exp (-r*E) * r * (k * spectralMass x k))) = Real.exp (-r*E) := by
    rw [integral_sub ha hb,integral_const_mul,integral_const_mul,h₁,← h₃]
    change _ - _ * E = _
    ring
  rw [h₅]
  refine hi.ge.trans (integral_mono (ha.sub hb) h₄ ?_)
  intro k
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.add_one_le_exp (-r*k - (-r*E))) (Real.exp_pos (-r*E)).le)
      (show 0 ≤ spectralMass x k from sq_nonneg _)
  rw [← Real.exp_add,add_sub_cancel] at h
  exact le_trans (by ring_nf; exact le_rfl) h

theorem laplace_lower (hn : ‖x.val‖ = 1) {r : ℝ} (hr : 0 ≤ r) :
    Real.exp (-r * (⟪x.val,GroupLaw.energy flow x⟫_ℂ).re) ≤ ‖laplace x r‖ :=
  (laplace_lower_re x hn hr).trans (Complex.re_le_norm _)

#print axioms laplace_real
#print axioms laplace_lower_re
#print axioms laplace_lower
end ADM.Slice.Hardy
