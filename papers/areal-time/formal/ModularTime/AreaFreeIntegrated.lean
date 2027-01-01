import ModularTime.AreaFreeAction

/-! Integrated angular speed limit on a segment ending no later
than the first crossing of one half. Speeds are almost-everywhere
bounds and may differ arbitrarily between outcomes. -/
noncomputable section
namespace ModularTime.Gowdy.Window
open Real Set MeasureTheory Filter Topology
set_option maxHeartbeats 1750000
variable {C T r : ℝ} {m p b v : ℝ → ℝ}

theorem young_abs {x B V : ℝ} (hb : 0 ≤ B) (hv : 0 ≤ V) (hr : 0 < r)
    (he : x^2 ≤ B*V) : 2*|x| ≤ r*B+(1/r)*V := by
  have h1 := sq_nonneg (r*B-(1/r)*V)
  have h2 : r*B*((1/r)*V) = B*V := by field_simp
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,sq_abs]
  linarith only [h1,h2,he]

theorem integrated (hc : 1 ≤ C) (ht : 0 ≤ T) (hr : 0 < r)
    (hm : Primitive T m (fun x => 2*p x))
    (h0 : ∀ x ∈ Icc 0 T, m x ∈ Icc (0:ℝ) (1/2))
    (hb : IntegrableOn b (Ioc 0 T)) (hv : IntegrableOn v (Ioc 0 T))
    (hs : ∀ᵐ x ∂volume.restrict (Ioc 0 T), 0 ≤ b x ∧ 0 ≤ v x ∧
      (p x)^2 ≤ b x*atten C (m x)*v x) :
    2*|action (1/C) (m T)-action (1/C) (m 0)| ≤
      r*(∫ s in Ioc 0 T, b s)+(1/r)*(∫ s in Ioc 0 T, v s) := by
  have hz {x : ℝ} (hx : x ∈ Icc 0 T) : m x < 1 := by linarith only [(h0 x hx).2]
  have h := hm.chain (A:=action (1/C)) (a:=toll (1/C))
    (fun x hx => action_deriv _ ⟨(h0 x hx).1,hz hx⟩)
    (fun _ hx => (toll_cont _ (hz hx)).comp_continuousWithinAt (hm.continuous ht _ hx))
  have h1 := h.2 T (right_mem_Icc.mpr ht)
  simp only [Function.comp_apply] at h1
  rw [← h1]
  apply le_trans (mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs) (by norm_num : (0:ℝ) ≤ 2))
  have h2 : IntegrableOn (fun x => r*b x) (Ioc 0 T) := hb.const_mul _
  have h3 : IntegrableOn (fun x => 1/r*v x) (Ioc 0 T) := hv.const_mul _
  rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,← integral_add h2 h3]
  apply integral_mono_ae (h.1.abs.const_mul (2:ℝ)) (h2.add h3)
  filter_upwards [hs,ae_restrict_mem (μ:=volume) measurableSet_Ioc] with x hx hx'
  simp only [Pi.add_apply]
  apply young_abs hx.1 hx.2.1 hr
  have hk := toll_form hc (h0 x (Ioc_subset_Icc_self hx'))
  linarith only [mul_le_mul_of_nonneg_left hx.2.2 (sq_nonneg (2*toll (1/C) (m x))),
    congrArg (fun t => b x*t*v x) hk]

end ModularTime.Gowdy.Window
