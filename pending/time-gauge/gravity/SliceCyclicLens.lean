import SliceConfidenceHalf

/-! # Localizing boundary control away from zero lag -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Cyclic
open Complex
variable {m d r τ L : ℝ} {z : ℂ}

/-- Real part is a Lorentzian centered on the tested boundary window. -/
def lens (m τ : ℝ) (z : ℂ) := (τ:ℂ) / (τ + (z - m*I))

theorem lens_re (m τ : ℝ) (z : ℂ) :
    (lens m τ z).re = τ*(τ+z.re)/((τ+z.re)^2+(z.im-m)^2) := by
  norm_num [lens,div_re,normSq_apply,pow_two]

theorem lens_bound (m : ℝ) (hp : 0 < τ) (hz : 0 ≤ z.re) :
    (lens m τ z).re ≤ 1 := by
  rw [lens_re,div_le_one (by positivity)]
  nlinarith [sq_nonneg (z.im-m),mul_nonneg hp.le hz]

theorem boundary (hd : 0 < d) {t : ℝ} (ht : d ≤ |t-m|) :
    (lens m τ (t * I)).re ≤ τ^2/d^2 := by
  have hk : d^2 ≤ (t-m)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ hd.le ht 2
  rw [lens_re]
  simp only [mul_re,ofReal_re,I_re,ofReal_im,I_im,mul_zero,sub_zero,
    mul_im,mul_one,add_zero,← sq]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith [sq_nonneg τ])

theorem lens_diff (m : ℝ) (hp : 0 < τ) (hz : 0 ≤ z.re) :
    DifferentiableAt ℂ (lens m τ) z := by
  have hn : (τ:ℂ) + (z - m*I) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  unfold lens
  fun_prop (disch := assumption)

theorem choose_lens (m : ℝ) (hd : 0 < d) (hr : 0 < r) :
    ∃ τ : ℝ, 0 < τ ∧ τ^2/d^2 < (lens m τ r).re := by
  have ha : Continuous (fun t : ℝ => t*((t+r)^2+m^2)) := by fun_prop
  have hb : Continuous (fun t : ℝ => (t+r)*d^2) := by fun_prop
  have hv := (ha.continuousAt (x := 0)).eventually_lt (hb.continuousAt (x := 0))
    (by simp; positivity)
  have hs' : ∀ᶠ τ : ℝ in 𝓝[>] 0, 0 < τ := self_mem_nhdsWithin
  obtain ⟨τ,hτ,hs⟩ := (hs'.and
    (hv.filter_mono nhdsWithin_le_nhds)).exists
  have hp : 0 < τ := hτ
  refine ⟨τ,hp,?_⟩
  rw [lens_re,ofReal_re,ofReal_im,zero_sub,neg_sq,
    div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_lt_mul_of_pos_left hs hp]

#print axioms lens_re
#print axioms lens_bound
#print axioms boundary
#print axioms lens_diff
#print axioms choose_lens

end Cyclic

end ADM.Slice
