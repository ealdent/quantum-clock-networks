import GowdyArealCovariantClock

/-! # Dilation covariance of the full time distribution

The characteristic function in time is the coefficient of translations in
energy. Dilations intertwine those translations, so the distribution rescales
exactly on arbitrary Hilbert-valued states. No integrability of the state
beyond square integrability is required. -/

noncomputable section
namespace ADM.Gowdy.ArealScaling
open Filter History MeasureTheory ArealEnergy ArealFourier ArealWindow
open scoped Topology InnerProductSpace ENNReal
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxRecDepth 3000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {a : ℝ}

theorem shift_dilate (ha : 0 < a) (p : ℝ) (x : Kin E) :
    shift p (dilate a x) = dilate a (shift (a*p) x) := by
  apply Lp.ext
  filter_upwards [shift_ae p (dilate a x),Weyl.shift_ae p (dilate_ae ha x),
    dilate_ae ha (shift (a*p) x),scale_ae ha (shift_ae (a*p) x)] with k h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄,mul_sub]

theorem dilate_inner (ha : 0 < a) (x y : Kin E) :
    ⟪dilate a x,dilate a y⟫_ℂ = ⟪x,y⟫_ℂ := by
  let V : Kin E →ₗᵢ[ℂ] Kin E :=
    { (dilate a).toLinearMap with norm_map' := dilate_norm ha }
  exact V.inner_map_map x y

theorem law_finite (x : Kin E) : IsFiniteMeasure (law x) :=
  ⟨by rw [law_univ]; exact ENNReal.ofReal_lt_top⟩

omit [InnerProductSpace ℂ E] in
theorem char_law (x : Kin E) (p : ℝ) :
    charFun (law x) p = ∫ q : ℝ, Weyl.phase (p*q) * (‖x q‖ : ℂ)^2 := by
  rw [charFun_apply_real,law,integral_withDensity_eq_integral_toReal_smul₀
    (integrable_norm_sq x).aemeasurable.ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  exact ae_of_all _ fun q => by
    simp only [ENNReal.toReal_ofReal (sq_nonneg _),Complex.real_smul,Complex.ofReal_pow,
      Weyl.phase,Complex.ofReal_mul,mul_comm]

variable [CompleteSpace E]

theorem char_time (x : Kin E) (p : ℝ) :
    charFun (law (fourier.symm x)) p = ⟪x,shift p x⟫_ℂ := by
  rw [char_law,← fourier.symm.inner_map_map x (shift p x),L2.inner_def]
  apply integral_congr_ae
  filter_upwards [inverse_shift_ae p x] with q hq
  rw [hq,inner_smul_right,inner_self_eq_norm_sq_to_K]
  rfl

theorem time_law_dilate (ha : 0 < a) (x : Kin E) :
    law (fourier.symm (dilate a x)) = (law (fourier.symm x)).map (fun q : ℝ => a*q) := by
  letI := law_finite (fourier.symm (dilate a x))
  letI := law_finite (fourier.symm x)
  apply Measure.ext_of_charFun
  funext p
  rw [charFun_map_mul,char_time,char_time,shift_dilate ha,dilate_inner ha]

#print axioms shift_dilate
#print axioms dilate_inner
#print axioms law_finite
#print axioms char_law
#print axioms char_time
#print axioms time_law_dilate

end ADM.Gowdy.ArealScaling
