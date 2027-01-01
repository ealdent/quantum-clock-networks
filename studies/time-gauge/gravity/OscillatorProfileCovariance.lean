import OscillatorProfileSpatial

/-! # Endpoint covariance and the residual spatial test on the initial vector -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator.Profile
open TorusSpace Filter Axis
open scoped InnerProductSpace ComplexConjugate Topology ContDiff
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2200


def spatialTest (X : Vec R) (m c : ℝ) (σ : R) : Module.End ℂ P :=
  D X - (c:ℂ)⁻¹ • generator m (rate (transport X σ) σ)

theorem D_onCore (X : Vec R) (m c : ℝ) {σ₀ σ : R} (h₀ : Positive σ₀) (h : Positive σ)
    (p : P) :
    D X (onCore m c σ₀ σ p) - onCore m c σ₀ σ (D X p) =
      (c:ℂ)⁻¹ • generator m (rate (transport X σ) σ - rate (transport X σ₀) σ₀)
        (onCore m c σ₀ σ p) := by
  rw [onCore,D_spin,dir_smul,dir_neg,dir_elapsed X c h₀ h,number_smul,←neg_smul,number_smul,
    Complex.ofReal_neg,Complex.ofReal_inv,generator,LinearMap.smul_apply]
  module

theorem state_covariant (X : Vec R) (m c : ℝ) {σ₀ σ : R} (h₀ : Positive σ₀) (h : Positive σ)
    (p : P) :
    HasDerivAt (fun t : ℝ => state m c (σ₀ + t • transport X σ₀)
      (σ + t • transport X σ) (embed p))
      ((-Complex.I) • (embed (D X (onCore m c σ₀ σ p)) - state m c σ₀ σ (embed (D X p)))) 0 := by
  have e := state_pair_derivative m c (Variation.line σ₀ (transport X σ₀))
    (Variation.line σ (transport X σ)) (by simpa using h₀) (by simpa using h) p
  rw [state_core m c _ _ (D X p),←map_sub,D_onCore _ _ _ h₀ h,map_smul,smul_smul]
  simpa only [zero_smul,add_zero,div_eq_mul_inv] using e

theorem number_sub (L M : R) (p : P) :
    number (L - M) p = number L p - number M p := by
  have e := number_add (L - M) M p
  rw [sub_add_cancel] at e
  exact (eq_sub_iff_add_eq.mpr e.symm)

theorem spatial_intertwine (X : Vec R) (m c : ℝ) {σ₀ σ : R} (h₀ : Positive σ₀) (h : Positive σ)
    (p : P) :
    spatialTest X m c σ (onCore m c σ₀ σ p) = onCore m c σ₀ σ (spatialTest X m c σ₀ p) := by
  have e := D_onCore X m c h₀ h p
  rw [spatialTest,spatialTest,LinearMap.sub_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    LinearMap.smul_apply,map_sub,map_smul,onCore_generator]
  rw [sub_eq_iff_eq_add.mp e]
  simp only [generator,LinearMap.smul_apply,number_sub,smul_sub]
  abel

theorem spatial_residual (X : Vec R) (m c : ℝ) {σ₀ σ : R} (h₀ : Positive σ₀)
    (h : Positive σ) (p : P) :
    embed (D X (onCore m c σ₀ σ p)) - Complex.I • _root_.deriv
      (fun t : ℝ => state m c σ₀ (σ + t • transport X σ) (embed p)) 0 =
      state m c σ₀ σ (embed (spatialTest X m c σ₀ p)) := by
  rw [state_core m c σ₀ σ (spatialTest X m c σ₀ p),←spatial_intertwine _ _ _ h₀ h,
    (state_derivative _ _ _ h _ _).deriv,spatialTest,LinearMap.sub_apply,LinearMap.smul_apply,
    map_sub,map_smul,smul_smul,div_eq_mul_inv,←mul_assoc,mul_neg,Complex.I_mul_I,
    neg_neg,one_mul]

theorem spatialTest_one (X : Vec R) (m c : ℝ) (p : P) :
    spatialTest X m c 1 p = D X p - ((m / (2*c) : ℝ):ℂ) • number (chart.div X) p := by
  have h : Positive 1 := fun x => by rw [map_one]; exact one_pos
  have a : chart.dir X 1 = 0 := by simp [Electric.Chart.dir]
  have b : rate (transport X 1) 1 = (1/2:ℝ) • chart.div X := by
    apply eval_ext
    intro x
    rw [rate_eval _ h,transport,a,zero_add,mul_one,map_one,div_one]
  rw [spatialTest,LinearMap.sub_apply,LinearMap.smul_apply,b,generator,LinearMap.smul_apply,
    number_smul,smul_smul,smul_smul]
  push_cast
  rw [show (c:ℂ)⁻¹ * (m:ℂ) * (1 / 2) = (m:ℂ) / (2*c) by
      rw [div_eq_mul_inv,div_eq_mul_inv,mul_inv]; ring]

#print axioms state_covariant
#print axioms spatial_intertwine
#print axioms spatial_residual
#print axioms spatialTest_one
end ADM.Quantum.HalfFock.Oscillator.Profile
