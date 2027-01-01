import WickScaleReference

/-!
A phase-calibrated binary measurement yields one signed quadrature.
It is a fair mixture of the first rank-one test and the complement
of the second. Two additional vacuum tests suffice for the signed rate.
-/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic.Window.Readout.Scale
open ADM.Gowdy ADM.Gowdy.Operator.Spectrum
open Flow Flow.DeSitter Flow.DeSitter.Torus
open Filter Set Wick
open scoped Topology InnerProductSpace ComplexConjugate ContDiff
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
variable {c d s t u v : ℝ} {f p : ℝ → ℂ}
open Binary
section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (p q : E)

def balanced (z : ℂ) : E →ₗ[ℂ] E :=
  (2:ℂ)⁻¹ • (LinearMap.id + click p q z - click p q (-z))

theorem balanced_prob (z : ℂ) (ψ : E) :
    prob (balanced p q z) ψ = ‖ψ‖^2 / 2 + difference p q z ψ := by
  simp only [balanced, difference, prob, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.add_apply, LinearMap.id_apply, inner_smul_right, inner_sub_right,
    inner_add_right, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow]
  rw [show (2:ℂ)⁻¹ = ((2:ℝ)⁻¹:ℝ) by norm_num]
  simp only [Complex.re_ofReal_mul, Complex.sub_re, Complex.add_re, Complex.ofReal_re]
  ring

theorem balanced_effect (z : ℂ) : Effect (balanced p q z) := by
  intro ψ
  rw [balanced_prob, difference]
  obtain ⟨a,b⟩ := click_effect p q z ψ
  obtain ⟨c,d⟩ := click_effect p q (-z) ψ
  constructor <;> linarith

theorem difference_eq (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (ho : ⟪p,q⟫_ℂ = 0)
    {z : ℂ} (hz : ‖z‖ = 1) (ψ : E) :
    difference p q z ψ = ((coherence p q ψ) * conj z).re := by
  rw [difference, click_prob p q hp hq ho hz,
    click_prob p q hp hq ho (show ‖-z‖ = 1 by rw [norm_neg, hz]),
    coherence_eq p q hp hq ho]
  generalize ⟪p,ψ⟫_ℂ = a
  generalize ⟪q,ψ⟫_ℂ = b
  simp [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

/-- No experimental derivative. The phase is set by the known reference slope. -/
theorem quadrature (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (ho : ⟪p,q⟫_ℂ = 0)
    {z : ℂ} (hz : z ≠ 0) {ψ : E} (hψ : ‖ψ‖ = 1) :
    (prob (balanced p q (z/(‖z‖:ℂ))) ψ - 1/2) / ‖z‖ =
      (coherence p q ψ / z).re := by
  have hu : ‖z/(‖z‖:ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hz)]
  rw [balanced_prob, hψ, one_pow, add_sub_cancel_left, difference_eq p q hp hq ho hu,
    Complex.div_re, Complex.normSq_eq_norm_sq, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, Complex.div_ofReal_re, Complex.div_ofReal_im]
  ring
end

/-- An ordered pair of vacuum probe probabilities. -/
def freePair (e : Catalog) (x : fixed e) : ℝ × ℝ :=
  (prob (Torus.probe e 0 1 1) x, prob (Torus.probe e 0 1 (-1)) x)

def freeRate (e : Catalog) (a : ℝ × ℝ) : ℝ :=
  Function.invFun (fun x : ℝ => x^3)
    ((Torus.k e 0)^3 * (Real.log (2*a.1-1) - Real.log (2*a.2-1)))

theorem freeRate_eq (e : Catalog) (c t : ℝ) :
    freeRate e (freePair e (Torus.state e c t)) = DeSitter.rate c t := by
  change Function.invFun (fun x : ℝ => x^3) (Torus.contrast e (Torus.state e c t) 0) = _
  rw [Torus.contrast_eq]
  exact Function.leftInverse_invFun (Odd.pow_injective (by decide : Odd 3)) _

#print axioms balanced_effect
#print axioms quadrature
#print axioms freeRate_eq
end ADM.Quantum.HJ.TensorCubic.Window.Readout.Scale
