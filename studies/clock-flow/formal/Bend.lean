import ClockFlow.Rectangle

/-! Integrating along two sides of a rectangle gives a difference
quotient at interior and boundary points by the same estimate. -/
noncomputable section
namespace ClockFlow.Edge
open Complex Filter Topology Set MeasureTheory
variable {f : ℂ → ℂ} {c h : ℝ} {z w : ℂ}

theorem short_side {u v x : ℝ} (p : x ∈ uIoc u v) : |x-u| ≤ |v-u| := by
  rcases le_total u v with a | a
  · rw [uIoc_of_le a] at p
    rw [abs_of_nonneg (sub_nonneg.mpr p.1.le),abs_of_nonneg (sub_nonneg.mpr a)]
    linarith [p.2]
  · rw [uIoc_of_ge a] at p
    rw [abs_of_nonpos (sub_nonpos.mpr p.2),abs_of_nonpos (sub_nonpos.mpr a)]
    linarith [p.1]

theorem nearby {x y : ℝ} (a : |x-z.re| ≤ |w.re-z.re|) (b : |y-z.im| ≤ |w.im-z.im|) :
    ‖(x:ℂ)+y*I-z‖ ≤ 2*‖w-z‖ := by
  rw [show (x:ℂ)+y*I-z = (↑(x-z.re) : ℂ)+↑(y-z.im)*I by
    push_cast; linear_combination re_add_im z]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_real,norm_real,norm_I,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,two_mul]
  exact add_le_add (a.trans (abs_re_le_norm (w-z))) (b.trans (abs_im_le_norm (w-z)))

theorem segment {x y ε : ℝ} {g : ℝ → ℂ} (hg : Continuous g) (p : 0 ≤ ε)
    (a : ∀ t ∈ uIoc x y, ‖g t-z‖ ≤ ε) (b : |y-x| ≤ ‖w‖) :
    ‖(∫ t in x..y, g t) - ↑(y-x)*z‖ ≤ ε*‖w‖ := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const a
  rw [intervalIntegral.integral_sub (hg.intervalIntegrable x y) (intervalIntegrable_const),
    intervalIntegral.integral_const,real_smul] at h
  exact h.trans (mul_le_mul_of_nonneg_left b p)

theorem Boundary.estimate (a : Boundary c h f)
    (p : z ∈ side c h) (l : c < w.re) {ε : ℝ} (e : 0 < ε)
    (d : ∀ t : ℂ, ‖t-z‖ ≤ 2*‖w-z‖ → ‖f t - f z‖ ≤ ε/2) :
    ‖prim f w - prim f z - (w-z) • f z‖ ≤ ε*‖w-z‖ := by
  have := a.cont
  have u := segment (z := f z) (g := fun x : ℝ => f (x+z.im*I))
    (by fun_prop) (show 0 ≤ ε/2 by positivity)
    (fun t ht => d _ (nearby (short_side ht) (by rw [sub_self,abs_zero]; exact abs_nonneg _)))
    (x := z.re) (y := w.re) (w := w-z) (abs_re_le_norm (w-z))
  have v := segment (z := f z) (g := fun y : ℝ => f (w.re+y*I))
    (by fun_prop) (show 0 ≤ ε/2 by positivity)
    (fun t ht => d _ (nearby le_rfl (short_side ht)))
    (x := z.im) (y := w.im) (w := w-z) (abs_im_le_norm (w-z))
  have t : (w-z) • f z=↑(w.re-z.re)*f z + I * (↑(w.im-z.im)*f z) := by
    rw [smul_eq_mul,show w-z=↑(w.re-z.re)+↑(w.im-z.im)*I from (re_add_im (w-z)).symm]
    ring
  rw [a.bend p l,t,add_sub_add_comm,← mul_sub]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_I,one_mul]
  exact (add_le_add u v).trans_eq (by ring)

theorem Boundary.derivative (a : Boundary c h f) (p : z ∈ side c h) :
    HasDerivAt (prim f) (f z) z := by
  rw [hasDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε e
  obtain ⟨δ,d,k⟩ := Metric.continuousAt_iff.mp (a.cont.continuousAt (x := z)) (ε/2)
    (by positivity)
  filter_upwards [Metric.ball_mem_nhds z (show 0 < δ/2 by positivity),
    continuous_re.continuousAt.eventually (lt_mem_nhds p.1)] with w hw l
  rw [Metric.mem_ball,dist_eq_norm] at hw
  exact a.estimate p l e fun t ht => le_of_lt (by
    rw [← dist_eq_norm]
    apply k
    rw [dist_eq_norm]
    linarith)

end ClockFlow.Edge
