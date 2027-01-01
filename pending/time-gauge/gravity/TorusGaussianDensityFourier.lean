import Mathlib.MeasureTheory.Measure.CharacteristicFunction
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-! # Uniqueness of an integrable complex density from its Fourier transform

The positive-measure argument in GowdyWeylDensity works with a finite reference
measure on a separable real Banach space by testing its continuous real dual.
-/
noncomputable section
namespace ADM.Quantum.Osgood.GaussianDensity
open MeasureTheory
open scoped ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] {m : Measure E}

private def weighted (m : Measure E) (g : E → ℝ) : Measure E :=
  m.withDensity (fun x => ENNReal.ofReal (g x))

omit [SecondCountableTopology E] [CompleteSpace E] [BorelSpace E] in
private theorem char_weighted {g : E → ℝ} (hg : Integrable g m)
    (hn : ∀ x, 0 ≤ g x) (p : StrongDual ℝ E) :
    charFunDual (weighted m g) p =
      ∫ x, Complex.exp (p x * Complex.I) * (g x : ℂ) ∂m := by
  rw [charFunDual_apply, weighted, integral_withDensity_eq_integral_toReal_smul₀
    hg.aemeasurable.ennreal_ofReal (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  exact integral_congr_ae (ae_of_all _ fun x => by
    simp only [ENNReal.toReal_ofReal (hn x), Complex.real_smul, mul_comm])

omit [SecondCountableTopology E] [CompleteSpace E] in
private theorem phase_integrable {g : E → ℂ} (hg : Integrable g m) (p : StrongDual ℝ E) :
    Integrable (fun x => Complex.exp (p x * Complex.I) * g x) m :=
  hg.bdd_mul (by fun_prop) ⟨1, fun _ => (Complex.norm_exp_ofReal_mul_I _).le⟩

variable [IsFiniteMeasure m]

private theorem real_zero {g : E → ℝ} (hg : Integrable g m)
    (hz : ∀ p : StrongDual ℝ E, (∫ x, Complex.exp (p x * Complex.I) * (g x : ℂ) ∂m) = 0) :
    ∀ᵐ x ∂m, g x = 0 := by
  let a := fun x => ‖g x‖ + g x
  let b := fun x => ‖g x‖
  have ha : Integrable a m := hg.norm.add hg
  have hb : Integrable b m := hg.norm
  have hna (x) : 0 ≤ a x := by
    simp only [a, Real.norm_eq_abs]
    linarith [neg_le_abs (g x)]
  have hnb (x) : 0 ≤ b x := norm_nonneg _
  letI : IsFiniteMeasure (weighted m a) := isFiniteMeasure_withDensity_ofReal ha.2
  letI : IsFiniteMeasure (weighted m b) := isFiniteMeasure_withDensity_ofReal hb.2
  have he : weighted m a = weighted m b := by
    apply Measure.ext_of_charFunDual
    funext p
    rw [char_weighted ha hna, char_weighted hb hnb]
    simp only [a, b, Complex.ofReal_add, mul_add]
    erw [integral_add (phase_integrable hb.ofReal p) (phase_integrable hg.ofReal p), hz p, add_zero]
    rfl
  have h := (withDensity_eq_iff_of_sigmaFinite ha.aemeasurable.ennreal_ofReal
    hb.aemeasurable.ennreal_ofReal).mp he
  filter_upwards [h] with x hx
  have e := (ENNReal.ofReal_eq_ofReal_iff (hna x) (hnb x)).mp hx
  simpa only [a, b, add_eq_left] using e

theorem fourier_zero {f : E → ℂ} (hf : Integrable f m)
    (hz : ∀ p : StrongDual ℝ E, (∫ x, Complex.exp (p x * Complex.I) * f x ∂m) = 0) :
    ∀ᵐ x ∂m, f x = 0 := by
  have hi : Integrable (fun x => conj (f x)) m := by
    apply hf.mono hf.1.star
    exact ae_of_all _ fun x => (Complex.norm_conj _).le
  have hc (p : StrongDual ℝ E) :
      (∫ x, Complex.exp (p x * Complex.I) * conj (f x) ∂m) = 0 := by
    calc
      _ = ∫ x, conj (Complex.exp ((-p) x * Complex.I) * f x) ∂m := by
        apply integral_congr_ae
        filter_upwards with x
        rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
          ContinuousLinearMap.neg_apply, Complex.ofReal_neg, neg_mul_neg]
      _ = 0 := by rw [integral_conj, hz, map_zero]
  have hr : ∀ᵐ x ∂m, (f x).re = 0 := by
    apply real_zero (g := fun x => (f x).re) hf.re
    intro p
    simp only [Complex.re_eq_add_conj, ← mul_div_assoc, mul_add]
    erw [integral_div, integral_add (phase_integrable hf p) (phase_integrable hi p), hz, hc]
    simp
  have hm : ∀ᵐ x ∂m, (f x).im = 0 := by
    apply real_zero (g := fun x => (f x).im) hf.im
    intro p
    simp only [Complex.im_eq_sub_conj, ← mul_div_assoc, mul_sub]
    erw [integral_div, integral_sub (phase_integrable hf p) (phase_integrable hi p), hz, hc]
    simp
  filter_upwards [hr, hm] with x hx hy
  exact Complex.ext hx hy

#print axioms fourier_zero

end ADM.Quantum.Osgood.GaussianDensity
