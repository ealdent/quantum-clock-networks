import OscillatorApproxProjection

/-! # Substitution and strong first variations of polynomial profiles -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator.Approx
open TorusSpace Filter Axis Profile
open scoped InnerProductSpace ComplexConjugate Topology ContDiff
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2200


structure Sample (K : Band) (M : ℝ) where
  σ : R
  r : R
  band : ∀ y, eval y σ ∈ K.interval
  cap : ∀ y, |eval y r| ≤ M

namespace Sample
variable {K : Band} {M : ℝ}

theorem positive (x : Sample K M) : Profile.Positive x.σ :=
  fun y => K.positive.trans_le (x.band y).1

theorem rate_bound (x : Sample K M) (y : Point) :
    |eval y (rate x.r x.σ)| ≤ M / K.lo := by
  rw [rate_eval _ x.positive,abs_div,abs_of_pos (x.positive y)]
  exact div_le_div₀ ((abs_nonneg _).trans (x.cap y)) (x.cap y) K.positive (x.band y).1

theorem rates (K : Band) (M : ℝ) :
    Labels (X := Sample K M) (fun _ x => rate x.r x.σ) (fun x => rate x.r x.σ) :=
  .same _ (fun x => x.rate_bound)

theorem directions (K : Band) (M : ℝ) :
    Labels (X := Sample K M) (fun _ x => x.r) (fun x => x.r) :=
  .same _ (fun x => x.cap)

end Sample

def subField (p : Polynomial ℝ) (σ : R) : R := Polynomial.aeval σ p

theorem subField_eval (p : Polynomial ℝ) (σ : R) (x : Point) :
    eval x (subField p σ) = p.eval (eval x σ) := by
  rw [subField,←Polynomial.aeval_algHom_apply,Polynomial.coe_aeval_eq_eval]

theorem subField_jet (p : Polynomial ℝ) (σ r : R) :
    Variation (fun t : ℝ => subField p (σ + t • r)) (subField (Polynomial.derivative p) σ * r) := by
  unfold subField
  induction p using Polynomial.induction_on with
  | C a =>
    simp only [Polynomial.aeval_C,Polynomial.derivative_C,map_zero,zero_mul]
    exact Variation.const _
  | add p q ih ik =>
    simp only [map_add,add_mul]
    exact ih.add ik
  | monomial n a ih =>
    rw [pow_succ,←mul_assoc,Polynomial.derivative_mul,Polynomial.derivative_X]
    simp only [map_mul,Polynomial.aeval_X,map_add,mul_one,add_mul]
    simpa only [map_mul,zero_smul,add_zero,mul_right_comm _ r σ] using
      ih.mul (Variation.line σ r)

theorem scalar_labels {K : Band} {M : ℝ} {p : ℕ → Polynomial ℝ} {f : ℝ → ℝ}
    (hc : ContinuousOn f K.interval)
    (a : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ y ∈ K.interval, |(p n).eval y - f y| < ε)
    {g : R → R} (e : ∀ σ, Profile.Positive σ → ∀ y, eval y (g σ) = f (eval y σ)) :
    Labels (X := Sample K M) (fun n x => subField (p n) x.σ) (fun x => g x.σ) := by
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨⟨max B 1,lt_of_lt_of_le one_pos (le_max_right _ _),?_⟩,?_⟩
  · rintro ⟨x,y⟩
    dsimp only
    rw [e _ x.positive]
    exact (hB _ (x.band y)).trans (le_max_left _ _)
  intro ε he
  filter_upwards [a ε he] with n hn w
  rw [subField_eval,e _ w.1.positive]
  exact hn _ (w.1.band _)

theorem Scalar.values {K : Band} {f d : ℝ → ℝ} (s : Scalar K f d)
    (M : ℝ) {g : R → R} (e : ∀ σ, Profile.Positive σ → ∀ y, eval y (g σ) = f (eval y σ)) :
    Labels (X := Sample K M) (fun n x => subField (s.poly n) x.σ) (fun x => g x.σ) :=
  scalar_labels s.hc (fun ε he => (s.close ε he).mono fun _ h t ht => (h t ht).1) e

theorem Scalar.derivs {K : Band} {f d : ℝ → ℝ} (s : Scalar K f d)
    (M : ℝ) {g : R → R} (e : ∀ σ, Profile.Positive σ → ∀ y, eval y (g σ) = d (eval y σ)) :
    Labels (X := Sample K M)
      (fun n x => subField (Polynomial.derivative (s.poly n)) x.σ * x.r)
      (fun x => g x.σ * x.r) :=
  Labels.mul (scalar_labels s.hd (fun ε he =>
    (s.close ε he).mono fun _ h t ht => (h t ht).2) e) (Sample.directions K M)

#print axioms subField_jet
#print axioms Scalar.values
#print axioms Scalar.derivs
end ADM.Quantum.HalfFock.Oscillator.Approx
