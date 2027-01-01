import ModularTime.AreaDateSobolev

/-! Integrated square completion on one interval for real Hilbert-space amplitudes.
The boundary terms will cancel at the two joins of the central interval. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Date
open Real Finset
set_option maxHeartbeats 1350000

open MeasureTheory
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {f v : ℝ → E} {q : ℝ → ℝ} {l r c t : ℝ}

def power (f : ℝ → E) (l r : ℝ) := ∫ t in l..r, ‖f t‖^2
def flux (f : ℝ → E) (q : ℝ → ℝ) (t : ℝ) := q t*‖f t‖^2
def change (f v : ℝ → E) (q : ℝ → ℝ) (c t : ℝ) :=
  (c-(q t)^2)*‖f t‖^2+q t*(2*⟪f t,v t⟫_ℝ)

structure Smooth (f v : ℝ → E) : Prop where
  derivative : ∀ t, HasDerivAt f (v t) t
  continuous : Continuous v

theorem Smooth.cont (h : Smooth f v) : Continuous f :=
  continuous_iff_continuousAt.mpr fun t => (h.derivative t).continuousAt

theorem Smooth.deriv_flux (h : Smooth f v)
    (hq : HasDerivAt q (c-(q t)^2) t) :
    HasDerivAt (flux f q) (change f v q c t) t := by
  have ht := h.derivative t
  have hi : HasDerivAt (fun u => ⟪f u,f u⟫_ℝ)
      (⟪f t,v t⟫_ℝ+⟪v t,f t⟫_ℝ) t :=
    ContinuousLinearMap.hasDerivAt_of_bilinear (B:=innerSL ℝ) ht ht
  simp only [real_inner_self_eq_norm_sq,real_inner_comm (f t) (v t),← two_mul] at hi
  exact hq.mul hi

theorem local_square (f v : ℝ → E) (q : ℝ → ℝ) (c t : ℝ) :
    change f v q c t ≤ ‖v t‖^2+c*‖f t‖^2 := by
  have h := sq_nonneg ‖v t-q t • f t‖
  rw [norm_sub_sq_real,real_inner_smul_right,real_inner_comm (f t) (v t),
    norm_smul,norm_eq_abs,mul_pow,sq_abs] at h
  unfold change
  linarith only [h]

theorem Smooth.local_bound (h : Smooth f v) (hl : l ≤ r)
    (hq : ∀ t ∈ Set.uIcc l r, HasDerivAt q (c-(q t)^2) t) :
    flux f q r - flux f q l ≤ power v l r + c*power f l r := by
  have hc : ContinuousOn q (Set.uIcc l r) :=
    fun t ht => (hq t ht).continuousAt.continuousWithinAt
  have h1 : ContinuousOn (change f v q c) (Set.uIcc l r) := by
    have ha := h.cont
    have hb := h.continuous
    unfold change
    fun_prop
  have hv := (h.continuous.norm.pow 2).intervalIntegrable (μ:=volume) l r
  have hf := (h.cont.norm.pow 2).intervalIntegrable (μ:=volume) l r
  have hi := h1.intervalIntegrable (μ:=volume)
  have ht := intervalIntegral.integral_mono_on hl hi (hv.add (hf.const_mul c))
    (fun t _ => local_square f v q c t)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f:=flux f q) (fun t ht => h.deriv_flux (hq t ht)) hi,
    intervalIntegral.integral_add hv (hf.const_mul c),intervalIntegral.integral_const_mul] at ht
  exact ht

omit [InnerProductSpace ℝ E] in
theorem power_join (hf : Continuous f) (l m r : ℝ) :
    power f l m + power f m r = power f l r :=
  intervalIntegral.integral_add_adjacent_intervals
    ((hf.norm.pow 2).intervalIntegrable _ _) ((hf.norm.pow 2).intervalIntegrable _ _)

end ModularTime.Gowdy.HistoryReader.Date
