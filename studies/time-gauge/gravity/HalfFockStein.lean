import HalfFockAverage

/-! # Integration by parts and faithfulness of one Gaussian step -/
noncomputable section
namespace ADM.Quantum.HalfFock
open TorusSpace MeasureTheory
open scoped ComplexConjugate
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 190000

namespace Line

def average (u : R) : Module.End ℂ P := moment u 0

theorem average_val (u : R) (p : P) (h : R) :
    (average u p).val h = ∫ t : ℝ, (rho t:ℂ) * p.val (h + t • u) := by
  rw [average,moment_val]
  simp only [term,weight_zero]

theorem average_one (u : R) : average u 1 = 1 := by
  apply ext
  intro h
  rw [average_val]
  change (∫ t : ℝ, (rho t:ℂ) * 1) = 1
  simp_rw [mul_one]
  rw [integral_complex_ofReal,mass,Complex.ofReal_one]

theorem average_adj (u : R) (p : P) : average u (adj p) = adj (average u p) := by
  apply ext
  intro h
  rw [average_val,adj_val,average_val,← integral_conj]
  simp only [adj_val,map_mul,Complex.conj_ofReal]

theorem average_d (u f : R) (p : P) : average u (d f p) = d f (average u p) :=
  moment_d u f p 0

private theorem first (u : R) (p : P) : moment u 1 p = average u (d u p) := by
  apply ext
  intro h
  let w : ℝ → ℂ := weight 0
  let dw : ℝ → ℂ := fun t => -weight 1 t
  let F : ℝ → ℂ := fun t => p.val (h+t • u)
  let dF : ℝ → ℂ := fun t => (d u p).val (h+t • u)
  have hw (t : ℝ) : HasDerivAt w (dw t) t := by
    unfold w dw
    rw [show weight 0 = (fun t => (rho t:ℂ)) from funext weight_zero]
    simp only [weight,pow_one]
    simpa only [Complex.ofReal_neg] using (rho_deriv t).ofReal_comp
  have hf (t : ℝ) : HasDerivAt F (dF t) t := deriv u h p t
  have h1 : Integrable (dw * F) := by
    have e : dw * F = -term u 1 p h := by
      funext t
      change -weight 1 t * F t = -(weight 1 t * F t)
      exact neg_mul _ _
    rw [e]
    exact (integrable u h p 1).neg
  have e := integral_mul_deriv_eq_deriv_mul_of_integrable hw hf
    (integrable u h (d u p) 0) h1 (integrable u h p 0)
  simp only [dw,neg_mul,integral_neg,neg_neg] at e
  exact e.symm

theorem average_step (u f : R) (p : P) :
    average u (field f * p) =
      field f * average u p + B f u • average u (d u p) := by
  rw [← first,average,moment_step]

theorem zero_on (u : R) (p : P) (h : R) (hz : ∀ t : ℝ, p.val (h+t • u) = 0) :
    (average u p).val h = 0 := by
  rw [average_val]
  simp only [hz,mul_zero,integral_zero]

private theorem real_term (u : R) (p : P) (h : R) (t : ℝ) :
    (term u 0 p h t).re = rho t * (p.val (h+t • u)).re := by
  simp [term,weight_zero]

theorem nonnegative (u : R) (p : P) (hp : ∀ y, 0 ≤ (p.val y).re) (h : R) :
    0 ≤ ((average u p).val h).re := by
  change 0 ≤ RCLike.re (∫ t, term u 0 p h t)
  rw [← integral_re (integrable _ _ _ _)]
  apply integral_nonneg
  intro t
  exact show 0 ≤ (term u 0 p h t).re by
    rw [real_term]
    exact mul_nonneg (rho_pos _).le (hp _)

theorem positive (u : R) (p : P) (hp : ∀ y, 0 ≤ (p.val y).re)
    (h : R) (s : ℝ) (hs : 0 < (p.val (h+s • u)).re) :
    0 < ((average u p).val h).re := by
  change 0 < RCLike.re (∫ t, term u 0 p h t)
  rw [← integral_re (integrable _ _ _ _)]
  have hw : Continuous rho := continuous_iff_continuousAt.2 fun t => (rho_deriv t).continuousAt
  have hf : Continuous (fun t : ℝ => p.val (h+t • u)) :=
    continuous_iff_continuousAt.2 fun t => (deriv u h p t).continuousAt
  refine integral_pos_of_integrable_nonneg_nonzero (x:=s) ?_ (integrable u h p 0).re ?_ ?_
  · change Continuous (fun t => (term u 0 p h t).re)
    simp_rw [real_term]
    exact hw.mul (Complex.continuous_re.comp hf)
  · intro t
    exact show 0 ≤ (term u 0 p h t).re by
      rw [real_term]
      exact mul_nonneg (rho_pos _).le (hp _)
  · exact show (term u 0 p h s).re ≠ 0 by
      rw [real_term]
      exact (mul_pos (rho_pos _) hs).ne'

#print axioms average_step
#print axioms positive
#print axioms average_one
#print axioms average_adj
end Line
end ADM.Quantum.HalfFock
