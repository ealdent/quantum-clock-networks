import GraphKinematicsMixture
import MovingGaugeDensity

/-! # Multiplication by a moving chart cutoff in a real square-root density -/
noncomputable section
namespace ADM.GraphKinematics
open Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000

open scoped ComplexConjugate

namespace Gaussian
open MeasureTheory MovingGauge
variable {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {γ ν : Measure E} [IsProbabilityMeasure γ] [IsProbabilityMeasure ν]


private theorem sqbound (r w χ X B : ℝ) (hw : |w| ≤ X) (he : |w-χ| ≤ B) :
    ‖((w*r : ℝ):ℂ) - (χ:ℂ)‖^2 ≤ 2*X^2*(r-1)^2 + 2*B^2 := by
  rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have hu := pow_le_pow_left₀ (abs_nonneg _) hw 2
  have hv := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at hu hv
  nlinarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg (r-1)),hv,
    sq_nonneg (w*(r-1) - (w-χ))]

theorem distance {χ w : E → ℝ} {P X B : ℝ}
    (hd : Dual γ ν P) (hp : 0 < P)
    {x : Lp ℂ 2 γ} (hx : ∀ᵐ z ∂γ, x z = (χ z:ℂ))
    (hw : Measurable w) (hb : ∀ z, |w z| ≤ X)
    (he : ∀ z, |w z-χ z| ≤ B) :
    ∃ y : Lp ℂ 2 γ,
      (∀ᵐ z ∂γ, y z = ((w z * Real.sqrt (likelihood ν γ z) : ℝ):ℂ)) ∧
      ‖y-x‖^2 ≤ 2*X^2*(P-1)+2*B^2 := by
  let f z : ℂ := ((w z * Real.sqrt (likelihood ν γ z) : ℝ):ℂ)
  have hf : Measurable f :=
    (hw.mul (ν.measurable_rnDeriv γ).ennreal_toReal.sqrt).complex_ofReal
  obtain ⟨hi,hj⟩ := hd.hellinger hp
  let g z := 2*X^2*(Real.sqrt (likelihood ν γ z)-1)^2 + 2*B^2
  have hg : Integrable g γ := (hi.const_mul _).add (integrable_const _)
  have hle : ∀ᵐ z ∂γ, ‖f z - x z‖^2 ≤ g z := by
    filter_upwards [hx] with z hz
    rw [hz]
    exact sqbound _ _ _ _ _ (hb z) (he z)
  have hm : AEStronglyMeasurable (fun z => f z - x z) γ :=
    hf.aestronglyMeasurable.sub (Lp.aestronglyMeasurable x)
  have hu : Integrable (fun z => ‖f z - x z‖^2) γ := by
    refine hg.mono' (hm.norm.aemeasurable.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hle] with z hz
    rwa [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have hf' : MemLp f 2 γ := by
    have h := ((memLp_two_iff_integrable_sq_norm hm).mpr hu).add (Lp.memLp x)
    exact h.ae_eq (Eventually.of_forall fun z => by
      change f z - x z + x z = _
      rw [sub_add_cancel])
  let y := hf'.toLp f
  refine ⟨y,hf'.coeFn_toLp,?_⟩
  have hv : ‖y-x‖^2 = ∫ z, ‖f z - x z‖^2 ∂γ := by
    rw [←show (⟪y-x,y-x⟫_ℂ).re = ‖y-x‖^2 from inner_self_eq_norm_sq (𝕜:=ℂ) _,
      L2.inner_def]
    refine (integral_re (L2.integrable_inner (𝕜:=ℂ) (y-x) (y-x))).symm.trans ?_
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub y x,hf'.coeFn_toLp] with z hz hzy
    change (⟪(y-x) z,(y-x) z⟫_ℂ).re = _
    rw [hz,Pi.sub_apply,show y z = f z from hzy]
    exact inner_self_eq_norm_sq (𝕜:=ℂ) (f z - x z)
  rw [hv]
  refine (integral_mono_ae hu hg hle).trans ?_
  unfold g
  rw [integral_add (hi.const_mul _) (integrable_const _),integral_const_mul]
  simpa using add_le_add_left (mul_le_mul_of_nonneg_left hj
    (show 0 ≤ 2*X^2 by positivity)) (2*B^2)

omit [NormedAddCommGroup E] [BorelSpace E] in
theorem view {T R : E → E} {χ : E → ℝ} {y : Lp ℂ 2 γ}
    (ht : Measurable T) (hr : Measurable R) (hi : Function.LeftInverse R T)
    (hc : Measurable χ) (ha : γ.map T ≪ γ)
    (hy : ∀ᵐ z ∂γ, y z = ((χ (R z) * Real.sqrt (likelihood (γ.map T) γ z) : ℝ):ℂ))
    {f : E → ℂ} (hf : Measurable f) {w : Lp ℂ 2 γ}
    (hw : ∀ᵐ z ∂γ, w z = f z * y z) :
    ⟪y,w⟫_ℂ = ∫ z, ((χ z:ℂ)^2)*f (T z) ∂γ := by
  letI : IsProbabilityMeasure (γ.map T) := Measure.isProbabilityMeasure_map ht.aemeasurable
  let u z := ((χ (R z):ℂ)^2)*f z
  have hu : Measurable u := ((hc.comp hr).complex_ofReal.pow_const 2).mul hf
  calc
    _ = ∫ z, (likelihood (γ.map T) γ z) • u z ∂γ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hy,hw] with z hz hyz
      rw [RCLike.inner_apply,hyz,hz,Complex.real_smul]
      change (f z * ((χ (R z) * Real.sqrt (likelihood (γ.map T) γ z) : ℝ):ℂ)) *
        conj (((χ (R z) * Real.sqrt (likelihood (γ.map T) γ z) : ℝ):ℂ)) = _
      rw [Complex.conj_ofReal,Complex.ofReal_mul]
      have he : (Real.sqrt (likelihood (γ.map T) γ z):ℂ)^2 =
          (likelihood (γ.map T) γ z:ℂ) := by
        rw [←Complex.ofReal_pow,Real.sq_sqrt (show 0 ≤ likelihood (γ.map T) γ z from ENNReal.toReal_nonneg)]
      unfold u
      rw [←he]
      ring
    _ = ∫ z, u z ∂(γ.map T) := integral_rnDeriv_smul ha
    _ = _ := by
      rw [integral_map ht.aemeasurable hu.aestronglyMeasurable]
      simp only [u,hi _]

end Gaussian
#print axioms Gaussian.distance
#print axioms Gaussian.view
end ADM.GraphKinematics
