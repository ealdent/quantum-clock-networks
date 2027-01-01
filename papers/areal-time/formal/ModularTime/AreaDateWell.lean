import ModularTime.AreaDateFlux

/-! The concentration inequality with arbitrary center and half-width. On
both tails the logarithmic derivative is constant, and the middle uses a cosine. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Date
open Real Finset
set_option maxHeartbeats 1350000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {f v : ℝ → E} {l r z w t : ℝ}

def beta (w z t : ℝ) := -w*tan (w*(t-z))
def decay (w τ : ℝ) := w*tan (w*τ)

theorem beta_deriv {τ : ℝ} (hw : 0 < w) (ha : w*τ < π/2)
    (ht : t ∈ Set.Icc (z-τ) (z+τ)) :
    HasDerivAt (beta w z) (-(w^2)-(beta w z t)^2) t := by
  have hc : 0 < cos (w*(t-z)) := by
    apply cos_pos_of_mem_Ioo
    constructor <;> linarith only [ha,mul_le_mul_of_nonneg_left ht.1 hw.le,
      mul_le_mul_of_nonneg_left ht.2 hw.le]
  have h := ((hasDerivAt_tan hc.ne').comp t
    (((hasDerivAt_id' t).sub_const z).const_mul w)).const_mul (-w)
  convert h using 1
  simp only [beta,tan_eq_sin_div_cos]
  field_simp
  linear_combination -1 * sin_sq_add_cos_sq (w*(t-z))

theorem Smooth.constant_tail (h : Smooth f v) (hl : l ≤ r) (c : ℝ) :
    c*‖f r‖^2 - c*‖f l‖^2 ≤ power v l r+c^2*power f l r := by
  apply h.local_bound (q:=fun _ => c) hl
  intro t _
  rw [sub_self]
  exact hasDerivAt_const _ _

theorem Smooth.well {τ : ℝ} (h : Smooth f v) (hw : 0 < w) (ht : 0 < τ)
    (ha : w*τ < π/2) (hl : l ≤ z-τ) (hr : z+τ ≤ r) (hf : f l=0) (hg : f r=0) :
    ((decay w τ)^2+w^2)*power f (z-τ) (z+τ) ≤
      (decay w τ)^2*power f l r + power v l r := by
  have hc : z-τ ≤ z+τ := by linarith
  have hl' := h.constant_tail hl (decay w τ)
  have hr' := h.constant_tail hr (-decay w τ)
  have hm := h.local_bound (q:=beta w z) (c:=-(w^2)) hc
    (fun t hh => beta_deriv hw ha (by rwa [Set.uIcc_of_le hc] at hh))
  have h1 : beta w z (z-τ) = decay w τ := by
    rw [beta,show z-τ-z = -τ by ring,mul_neg,tan_neg,decay]
    ring
  have h2 : beta w z (z+τ) = -decay w τ := by
    rw [beta,add_sub_cancel_left,decay,neg_mul]
  rw [flux,flux,h1,h2] at hm
  rw [hf,norm_zero] at hl'
  rw [hg,norm_zero] at hr'
  rw [← power_join h.cont l (z-τ) r,← power_join h.cont (z-τ) (z+τ) r,
    ← power_join h.continuous l (z-τ) r,← power_join h.continuous (z-τ) (z+τ) r]
  linarith only [hl',hr',hm]

end ModularTime.Gowdy.HistoryReader.Date
