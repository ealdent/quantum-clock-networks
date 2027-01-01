import OscillatorApproxSubstitution

/-! # Polynomial label families for the logarithmic phase -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator.Approx
open TorusSpace Filter Axis Profile
open scoped InnerProductSpace ComplexConjugate Topology ContDiff
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2200


/-- The polynomial is applied pointwise only before a finite projection.
After precomposing with any cylindrical profile, the result is cylindrical. -/
structure Coefficient (K : Band) (f : R → R) (g : R → R → R) where
  value : ℕ → R → R
  slope : ℕ → R → R → R
  finite : ∀ n {F}, Cyl F → Cyl (fun σ => value n (F σ))
  germ : ∀ n σ r, Variation (fun t : ℝ => value n (σ + t • r)) (slope n σ r)
  tracks : ∀ M, Labels (X := Sample K M) (fun n x => value n x.σ) (fun x => f x.σ)
  first : ∀ M, Labels (X := Sample K M)
    (fun n x => slope n x.σ x.r) (fun x => g x.σ x.r)

namespace Coefficient
variable {K : Band}

def ofScalar {u v : ℝ → ℝ} (s : Scalar K u v)
    {f : R → R} {g : R → R → R}
    (h : ∀ σ, Profile.Positive σ → ∀ y, eval y (f σ) = u (eval y σ))
    (d : ∀ σ, Profile.Positive σ → ∀ y, eval y (g σ 1) = v (eval y σ))
    (e : ∀ σ r, Profile.Positive σ → g σ r = g σ 1 * r) : Coefficient K f g where
  value n := subField (s.poly n)
  slope n σ r := subField (Polynomial.derivative (s.poly n)) σ * r
  finite n _ b := b.poly _
  germ n := subField_jet _
  tracks M := s.values M h
  first M := by
    have b := s.derivs M (g := fun σ => g σ 1) d
    rwa [show (fun x : Sample K M => g x.σ x.r) = (fun x => g x.σ 1 * x.r)
      from funext (fun x => e _ _ x.positive)]

def mul {f : R → R} {g : R → R → R} (a : Coefficient K f g) (l : R) :
    Coefficient K (fun σ => f σ*l) (fun σ r => g σ r*l) where
  value n σ := a.value n σ * l
  slope n σ r := a.slope n σ r * l
  finite n _ b := (a.finite n b).mul (.const _)
  germ n σ r := by
    simpa only [mul_zero,add_zero] using (a.germ n σ r).mul (Variation.const l)
  tracks M := (a.tracks M).mul (.constant _)
  first M := (a.first M).mul (.constant _)

private theorem nonzero (x : ℝ) (h : x ∈ K.interval) : x ≠ 0 :=
  (K.positive.trans_le h.1).ne'

private theorem log_continuous (t : ℝ) :
    ContinuousOn (fun x => t * Real.log x) K.interval :=
  continuousOn_const.mul (Real.continuousOn_log.mono (fun _ hx => nonzero _ hx))

private theorem slope_continuous (t : ℝ) :
    ContinuousOn (fun x : ℝ => t * x⁻¹) K.interval :=
  continuousOn_const.mul (continuousOn_id.inv₀ (fun x h => nonzero x h))

def cosine (K : Band) (t : ℝ) :
    Coefficient K (fun σ => cosProfile (t • logR σ))
      (fun σ r => -(sinProfile (t • logR σ) * (t • rate r σ))) := by
  let a := scalar K (fun x => Real.cos (t * Real.log x))
    (fun x => -Real.sin (t * Real.log x) * (t * x⁻¹))
    (fun x h => ((Real.hasDerivAt_log (nonzero x h)).const_mul t).cos)
    ((Real.continuous_sin.comp_continuousOn (log_continuous t)).neg.mul (slope_continuous t))
  apply ofScalar a
  · intro σ h y
    rw [cos_eval,map_smul,smul_eq_mul,log_eval h]
  · intro σ h y
    rw [map_neg,map_mul,sin_eval,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
      log_eval h,rate_eval _ h,map_one,one_div,neg_mul]
  · intro σ r h
    apply eval_ext
    intro y
    simp only [map_mul,map_neg,map_smul,smul_eq_mul,rate_eval _ h,map_one]
    ring

def sine (K : Band) (t : ℝ) :
    Coefficient K (fun σ => sinProfile (t • logR σ))
      (fun σ r => cosProfile (t • logR σ) * (t • rate r σ)) := by
  let a := scalar K (fun x => Real.sin (t * Real.log x))
    (fun x => Real.cos (t * Real.log x) * (t * x⁻¹))
    (fun x h => ((Real.hasDerivAt_log (nonzero x h)).const_mul t).sin)
    ((Real.continuous_cos.comp_continuousOn (log_continuous t)).mul (slope_continuous t))
  apply ofScalar a
  · intro σ h y
    rw [sin_eval,map_smul,smul_eq_mul,log_eval h]
  · intro σ h y
    rw [map_mul,cos_eval,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
      log_eval h,rate_eval _ h,map_one,one_div]
  · intro σ r h
    apply eval_ext
    intro y
    simp only [map_mul,map_smul,smul_eq_mul,rate_eval _ h,map_one]
    ring

#print axioms ofScalar
#print axioms cosine
#print axioms sine
end Coefficient
end ADM.Quantum.HalfFock.Oscillator.Approx
