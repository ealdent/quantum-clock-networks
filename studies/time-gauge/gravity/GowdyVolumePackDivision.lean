import GowdyVolumePackBase

/-! # The reciprocal packet on an interval separated from zero

The same estimate works for positive and negative momentum carriers.
It supplies a bounded reciprocal norm and preserves the interval of
support, prior to applying the area evolution. -/

noncomputable section
namespace ADM.Gowdy.VolumePack
open Filter History MeasureTheory Set VolumeFlow VolumeProp VolumeTrace
open ArealFourier (fourier tensor)
open ArealWindow (event law)
open scoped Topology InnerProductSpace ENNReal
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1100000
set_option maxRecDepth 3200

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {s t l r : ℝ} {v : E} {x : Kin E}

theorem OnInterval.divide_of_gap (hx : OnInterval s x) {d : ℝ} (hd : 0 < d)
    (hg : ∀ k ∈ Icc s (s+1), d ≤ |k|) :
    ∃ z : Kin E, TimesK z x ∧ OnInterval s z ∧ ‖z‖ ≤ ‖x‖ / d := by
  let g := fun k : ℝ => (k:ℂ)⁻¹ • x k
  have hb : ∀ᵐ k : ℝ, ‖g k‖ ≤ d⁻¹ * ‖x k‖ := by
    filter_upwards [hx] with k hk
    change ‖(k:ℂ)⁻¹ • x k‖ ≤ _
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs]
    by_cases h : k ∈ Icc s (s+1)
    · exact mul_le_mul_of_nonneg_right (inv_anti₀ hd (hg k h)) (norm_nonneg _)
    rw [hk h,norm_zero,mul_zero,mul_zero]
  have hm : MemLp g 2 (volume : Measure ℝ) := by
    have h : Measurable (fun k : ℝ => (k:ℂ)⁻¹) := Complex.continuous_ofReal.measurable.inv
    exact (Lp.memLp x).of_le_mul (c := d⁻¹)
      (h.aestronglyMeasurable.smul (Lp.memLp x).1) hb
  refine ⟨hm.toLp g,?_,?_,?_⟩
  · filter_upwards [hm.coeFn_toLp,hx] with k hk he
    rw [hk]
    change (k:ℂ) • ((k:ℂ)⁻¹ • x k) = x k
    by_cases h : k ∈ Icc s (s+1)
    · exact smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr (abs_pos.mp (hd.trans_le (hg k h)))) _
    rw [he h,smul_zero,smul_zero]
  · filter_upwards [hm.coeFn_toLp,hx] with k hk he hs
    rw [hk]
    change (k:ℂ)⁻¹ • x k = 0
    rw [he hs,smul_zero]
  · have h : ‖hm.toLp g‖ ≤ ‖(d⁻¹:ℝ) • x‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [hm.coeFn_toLp,hb,Lp.coeFn_smul (d⁻¹:ℝ) x] with k hk he hs
      rw [hk,hs,Pi.smul_apply,norm_smul (d⁻¹ : ℝ),Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd)]
      exact he
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd),inv_mul_eq_div] at h
    exact h

theorem OnInterval.divide (hx : OnInterval s x) (hs : 0 < s) :
    ∃ z : Kin E, TimesK z x ∧ OnInterval s z ∧ ‖z‖ ≤ ‖x‖ / s :=
  hx.divide_of_gap hs (fun k hk => hk.1.trans (le_abs_self k))

theorem OnInterval.divide_neg (hx : OnInterval s x) (hs : s+1 < 0) :
    ∃ z : Kin E, TimesK z x ∧ OnInterval s z ∧ ‖z‖ ≤ ‖x‖ / -(s+1) :=
  hx.divide_of_gap (neg_pos.mpr hs) (fun k hk => (neg_le_neg hk.2).trans (neg_le_abs k))

theorem divide (v : E) (hs : 0 < s) :
    ∃ z : Kin E, TimesK z (X v s) ∧ Band (|s|+1) z := by
  obtain ⟨z,hz,hb,_⟩ := (X_support v s).divide hs
  exact ⟨z,hz,hb.band⟩

#print axioms OnInterval.divide_of_gap
#print axioms OnInterval.divide
#print axioms OnInterval.divide_neg
#print axioms divide

end ADM.Gowdy.VolumePack
