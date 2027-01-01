import GowdyArealWindowBase
import GowdyWeylAction
import Mathlib.MeasureTheory.Measure.CharacteristicFunction
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-! # Reciprocal momentum characters determine all momentum projections

The inner products are integrable complex densities. To test their equality,
apply characteristic function uniqueness to positive densities transported
by the Borel involution k ↦ k⁻¹, separately for real and imaginary parts. -/

noncomputable section
namespace ADM.Gowdy.VolumeUVDirect
open MeasureTheory Filter
open History (Kin)
open Weyl (phase phase_star phase_norm phase_cont)
open ArealWindow (event event_coefficient)
open scoped InnerProductSpace
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 210000

private theorem phase_integrable {f : ℝ → ℂ} (hf : Integrable f) (p : ℝ) :
    Integrable (fun k => phase (p/k) * f k) :=
  hf.bdd_mul (phase_cont.measurable.comp (measurable_const.div measurable_id)).aestronglyMeasurable
    ⟨1, fun _ => (phase_norm _).le⟩

private def density (f : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity (fun k => ENNReal.ofReal (f k))

private theorem density_char {f : ℝ → ℝ} (hf : Integrable f)
    (hn : ∀ k, 0 ≤ f k) (p : ℝ) :
    charFun ((density f).map (fun k : ℝ => k⁻¹)) p =
      ∫ k : ℝ, phase (p/k) * (f k : ℂ) := by
  rw [charFun_apply_real, integral_map measurable_inv.aemeasurable (by fun_prop), density,
    integral_withDensity_eq_integral_toReal_smul₀ hf.aemeasurable.ennreal_ofReal
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  exact ae_of_all _ fun k => by
    simp only [ENNReal.toReal_ofReal (hn k), Complex.real_smul, phase, div_eq_mul_inv,
      Complex.ofReal_mul, mul_comm]

private theorem reciprocal_real_zero {f : ℝ → ℝ} (hf : Integrable f)
    (hz : ∀ p : ℝ, (∫ k : ℝ, phase (p/k) * (f k : ℂ)) = 0) :
    ∀ᵐ k : ℝ, f k = 0 := by
  let a := fun k => ‖f k‖ + f k
  let b := fun k => ‖f k‖
  have ha : Integrable a := hf.norm.add hf
  have hb : Integrable b := hf.norm
  have hna (k) : 0 ≤ a k := by
    simpa only [a, Real.norm_eq_abs] using neg_le_iff_add_nonneg.mp (neg_le_abs (f k))
  have hnb (k) : 0 ≤ b k := norm_nonneg _
  letI : IsFiniteMeasure (density a) := isFiniteMeasure_withDensity_ofReal ha.2
  letI : IsFiniteMeasure (density b) := isFiniteMeasure_withDensity_ofReal hb.2
  have he : (density a).map Inv.inv = (density b).map Inv.inv := by
    apply Measure.ext_of_charFun
    funext p
    rw [density_char ha hna, density_char hb hnb]
    simp only [a, b, Complex.ofReal_add, mul_add]
    erw [integral_add (phase_integrable hb.ofReal p) (phase_integrable hf.ofReal p), hz p,
      add_zero]
    rfl
  have hi := congrArg (fun μ : Measure ℝ => μ.map Inv.inv) he
  have hinv : (Inv.inv : ℝ → ℝ) ∘ Inv.inv = id := funext inv_inv
  change ((density a).map Inv.inv).map Inv.inv = ((density b).map Inv.inv).map Inv.inv at hi
  rw [Measure.map_map measurable_inv measurable_inv, Measure.map_map measurable_inv measurable_inv,
    hinv, Measure.map_id, Measure.map_id] at hi
  have h := (withDensity_eq_iff_of_sigmaFinite ha.aemeasurable.ennreal_ofReal
    hb.aemeasurable.ennreal_ofReal).mp hi
  filter_upwards [h] with k hk
  have e := (ENNReal.ofReal_eq_ofReal_iff (hna k) (hnb k)).mp hk
  simpa only [a, b, add_eq_left] using e

/-- Uniqueness for the reciprocal Fourier coefficients of any complex L¹ density. -/
theorem reciprocal_zero {f : ℝ → ℂ} (hf : Integrable f)
    (hz : ∀ p : ℝ, (∫ k : ℝ, phase (p/k) * f k) = 0) :
    ∀ᵐ k : ℝ, f k = 0 := by
  have hi : Integrable (fun k => star (f k)) := by
    apply hf.mono hf.1.star
    exact ae_of_all _ fun k => (norm_star _).le
  have hc (p : ℝ) : (∫ k : ℝ, phase (p/k) * star (f k)) = 0 := by
    calc
      _ = ∫ k : ℝ, (starRingEnd ℂ) (phase (-p/k) * f k) := by
        apply integral_congr_ae
        exact ae_of_all _ fun k => by
          change _ = star _
          rw [star_mul, phase_star, neg_div, neg_neg, mul_comm]
      _ = 0 := by rw [integral_conj, hz, map_zero]
  have hr : ∀ᵐ k : ℝ, (f k).re = 0 := by
    apply reciprocal_real_zero (f := fun k => (f k).re) hf.re
    intro p
    simp only [Complex.re_eq_add_conj, ← mul_div_assoc, mul_add]
    erw [integral_div, integral_add (phase_integrable hf p) (phase_integrable hi p), hz, hc]
    simp
  have hm : ∀ᵐ k : ℝ, (f k).im = 0 := by
    apply reciprocal_real_zero (f := fun k => (f k).im) hf.im
    intro p
    simp only [Complex.im_eq_sub_conj, ← mul_div_assoc, mul_sub]
    erw [integral_div, integral_sub (phase_integrable hf p) (phase_integrable hi p), hz, hc]
    simp
  filter_upwards [hr, hm] with k hk hi
  exact Complex.ext hk hi

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Equality of all tested integrals identifies the adjoint relation fibrewise
for each pair of input histories. -/
theorem char_inner_ae (T : Kin E →L[ℂ] Kin E)
    (h : ∀ p : ℝ, ∀ X Y : Kin E, (∫ k : ℝ, phase (p/k) * ⟪X k,T Y k⟫_ℂ) =
      ∫ k : ℝ, phase (p/k) * ⟪(ContinuousLinearMap.adjoint T) X k,Y k⟫_ℂ)
    (X Y : Kin E) :
    ∀ᵐ k : ℝ, ⟪X k,T Y k⟫_ℂ = ⟪(ContinuousLinearMap.adjoint T) X k,Y k⟫_ℂ := by
  have hf := L2.integrable_inner (𝕜 := ℂ) X (T Y)
  have hg := L2.integrable_inner (𝕜 := ℂ) ((ContinuousLinearMap.adjoint T) X) Y
  suffices hz : ∀ᵐ k : ℝ, ⟪X k,T Y k⟫_ℂ - ⟪(ContinuousLinearMap.adjoint T) X k,Y k⟫_ℂ = 0 from
    hz.mono fun _ hk => sub_eq_zero.mp hk
  apply reciprocal_zero (hf.sub hg)
  intro p
  simp only [Pi.sub_apply, mul_sub]
  rw [integral_sub (phase_integrable hf p) (phase_integrable hg p), h, sub_self]

/-- A bounded operator passing every reciprocal phase test commutes with
each measurable momentum projection. -/
theorem char_local (T : Kin E →L[ℂ] Kin E)
    (h : ∀ p : ℝ, ∀ X Y : Kin E, (∫ k : ℝ, phase (p/k) * ⟪X k,T Y k⟫_ℂ) =
      ∫ k : ℝ, phase (p/k) * ⟪(ContinuousLinearMap.adjoint T) X k,Y k⟫_ℂ)
    (S : Set ℝ) (hS : MeasurableSet S) (Y : Kin E) :
    T (event hS Y) = event hS (T Y) := by
  apply ext_inner_left ℂ
  intro X
  rw [← ContinuousLinearMap.adjoint_inner_left, event_coefficient, event_coefficient]
  symm
  exact integral_congr_ae (ae_restrict_of_ae (char_inner_ae T h X Y))

#print axioms reciprocal_zero
#print axioms char_inner_ae
#print axioms char_local

end ADM.Gowdy.VolumeUVDirect
