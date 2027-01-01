import ModularTime.AreaWindowUnit

/-! A prescribed uniform clock density. Scalar amplitudes of outcomes
have free boundary values. The sharp side price is k tanh(kT), so the
least expensive evaluation on the full interval is at an endpoint. -/
noncomputable section
namespace ModularTime.Gowdy.Window
open Real Set MeasureTheory
set_option maxHeartbeats 1750000

variable {T x k : ℝ} {F f : ℝ → ℝ}

def freeSlope (k t : ℝ) := k*sinh (k*t)/cosh (k*t)

theorem free_deriv (k t : ℝ) :
    HasDerivAt (freeSlope k) (k^2-freeSlope k t^2) t := by
  have h : HasDerivAt (fun x => k*x) k t := by simpa using (hasDerivAt_id' t).const_mul k
  convert (h.sinh.const_mul k).div h.cosh (cosh_pos _).ne' using 1
  unfold freeSlope
  have hp := cosh_pos (k*t)
  field_simp

theorem free_join {r : ℝ} (hk : 0 ≤ k) (hx : 0 ≤ x) (hr : 0 ≤ r) :
    freeSlope k (x+r) ≤ freeSlope k x+freeSlope k r := by
  have h1 := cosh_pos (k*x)
  have h2 := cosh_pos (k*r)
  have h3 := sinh_nonneg_iff.mpr (mul_nonneg hk hx)
  have h4 := sinh_nonneg_iff.mpr (mul_nonneg hk hr)
  have h5 := cosh_pos (k*(x+r))
  rw [mul_add,cosh_add] at h5
  unfold freeSlope
  rw [mul_add,sinh_add,cosh_add]
  field_simp
  linarith only [mul_nonneg (mul_nonneg (mul_nonneg hk (sq_nonneg (sinh (k*x)))) h4) h2.le,
    mul_nonneg (mul_nonneg (mul_nonneg hk (sq_nonneg (sinh (k*r)))) h3) h1.le]

theorem free_bound (h : Primitive T F f) (ht : 0 ≤ T)
    (hi : IntegrableOn (fun x => f x^2) (Ioc 0 T)) (k : ℝ) :
    freeSlope k T*F T^2 ≤ mass T f+k^2*mass T F := by
  have hc : Continuous (freeSlope k) := continuous_iff_continuousAt.mpr
    (fun x => (free_deriv k x).continuousAt)
  have h1 := of_derivative (T:=T) (f:=fun x => k^2-(freeSlope k x)^2)
    (continuousOn_const.sub (hc.continuousOn.pow 2)) (fun x _ => free_deriv k x)
  have h2 := h1.product ht (h.square ht)
  have he := h2.2 _ (right_mem_Icc.mpr ht)
  dsimp only at he
  rw [show freeSlope k 0 = 0 by simp [freeSlope],zero_mul,sub_zero] at he
  have h3 : IntegrableOn (fun x => k^2*F x^2) (Ioc 0 T) :=
    (((h.continuous ht).pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self).const_mul _
  unfold mass
  rw [← he,← integral_const_mul,← integral_add hi h3]
  apply integral_mono_ae h2.1 (hi.add h3)
  filter_upwards with x
  simp only [Pi.add_apply]
  linarith only [sq_nonneg (f x-freeSlope k x*F x)]

theorem free_window {G g : ℝ → ℝ} (hk : 0 ≤ k) (hx : x ∈ Icc (0:ℝ) 1)
    (hf : Primitive x F f) (hg : Primitive (1-x) G g) (hw : F x = G (1-x))
    (hi : IntegrableOn (fun t => f t^2) (Ioc 0 x))
    (hj : IntegrableOn (fun t => g t^2) (Ioc 0 (1-x))) :
    freeSlope k 1*F x^2 ≤ mass x f+mass (1-x) g + k^2*(mass x F+mass (1-x) G) := by
  have h0 := sub_nonneg.mpr hx.2
  have h1 := free_bound hf hx.1 hi k
  have h2 := free_bound hg h0 hj k
  have h3 := free_join hk hx.1 h0
  rw [← hw] at h2
  rw [add_sub_cancel] at h3
  linarith only [h1,h2,mul_le_mul_of_nonneg_right h3 (sq_nonneg (F x))]

end ModularTime.Gowdy.Window
