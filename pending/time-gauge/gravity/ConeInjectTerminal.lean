import ConeInjectUniform

/-! # The terminal diagonal vanishes when the position tends to zero

At *fixed* smoothing scale the tested terminal velocity is controlled
by the initial L² norm, with a constant allowed to diverge as h shrinks.
-/
noncomputable section
namespace ADM.Cone.KG.Observe.Smooth
open MeasureTheory Set Filter
open scoped Interval Topology ContDiff InnerProductSpace
set_option maxHeartbeats 900000
variable {κ v h : ℝ} {U : ℝ × ℝ → ℝ} {f g : Field}

private theorem diag_bound (F A : Field) {X Y C t x : ℝ} (hh : 0 < h)
    (hx : x ∈ Icc (-h⁻¹) h⁻¹) (hz : ‖F (t,x)‖ ≤ 500*X) (ha : ‖A (t,x)‖ ≤ C*Y) :
    ‖row h F F A A (t,x)‖ ≤ 1000*C*(X*Y) := by
  rw [row, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  apply (mul_le_mul_of_nonneg_right (cut_le hh hx) (norm_nonneg _)).trans
  rw [one_mul, wedge]
  apply (norm_sub_le _ _).trans
  rw [norm_mul, norm_mul, norm_star, norm_star]
  linarith only [mul_le_mul hz ha (norm_nonneg _) ((norm_nonneg _).trans hz)]

theorem test_initial (hh : 0 < h) (s : ℝ) (f : State v U κ) :
    ‖test h s f.1 0‖ ≤ firstRate κ * (‖position s f‖ * ‖position 0 f‖) := by
  apply pair_bound (interval_order hh) (first_nn κ) h s 0 f f
  intro x hx
  exact diag_bound _ _ hh hx (S_size f.2.1.smooth.continuous h (s,x)) (init_bound h f x)

private theorem test_rate (hh : 0 < h) (s : ℝ) (f : State v U κ) {B L : ℝ}
    (hb : 0 ≤ B) (hl : 0 ≤ L) (t : ℝ)
    (hd : ∀ x ∈ Icc (-h⁻¹) h⁻¹, ∀ r ∈ Icc (0:ℝ) 1, |U (t,x)-U (t,x+h*r)| ≤ B)
    (hp : ∀ x ∈ Icc (-h⁻¹) h⁻¹, |U (t,x)| ≤ L) :
    ‖total h (frozen s (S h f.1)) (frozen s (S h f.1))
        (S h (dt (dt f.1))) (S h (dt (dt f.1))) t‖ ≤
      1000 * (500*B + v^2*(500 / h^2) + L*500) * (‖position s f‖ * ‖position t f‖) := by
  apply pair_bound (interval_order hh) (by positivity) h s t f f
  intro x hx
  exact diag_bound _ _ hh hx (S_size f.2.1.smooth.continuous h (s,x))
    (dtt_size f.2.1 hh (t,x) (hd x hx) (hp x hx))

theorem Q_terminal (hv : v ≠ 0) (hu : Regular U) (hc : Controlled U) (κ s : ℝ)
    (hh : h ∈ Ioc (0:ℝ) 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : State v U κ,
      ‖Q h f.1 f.1 s‖ ≤ C * (‖position s f‖ * ‖position 0 f‖) := by
  obtain ⟨M,hM,hm⟩ := positions_bounded hv hu κ s
  obtain ⟨B,hB,hb⟩ := hc s
  obtain ⟨L,hL⟩ := ((isCompact_uIcc (a := (0:ℝ)) (b := s)).prod
    (isCompact_Icc (a := -h⁻¹) (b := h⁻¹))).exists_bound_of_continuousOn
      hu.smooth.continuous.continuousOn
  let K := 1000 * (500*B + v^2*(500 / h^2) + |L| * 500)
  have hk : 0 ≤ K := by unfold K; positivity
  refine ⟨firstRate κ + K*M*|s|, ?_, fun f => ?_⟩
  · have := first_nn κ
    positivity
  rw [← test_at]
  apply integrate_bound (test_deriv h s f.2.1.smooth) (test_initial hh.1 s f)
  intro t ht
  have hp (x : ℝ) (hx : x ∈ Icc (-h⁻¹) h⁻¹) : |U (t,x)| ≤ |L| :=
    (hL (t,x) ⟨ht,hx⟩).trans (le_abs_self _)
  apply (test_rate hh.1 s f hB (abs_nonneg _) t (hb t ht h hh) hp).trans
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hm t ht f) (norm_nonneg (position s f))) hk).trans_eq
  ring

#print axioms test_initial
#print axioms Q_terminal
end ADM.Cone.KG.Observe.Smooth
