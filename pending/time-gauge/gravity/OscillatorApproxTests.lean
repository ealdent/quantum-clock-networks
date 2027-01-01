import OscillatorApproxHilbert

/-! # Quantitative bounds for the weak generator graph -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator.Approx
open TorusSpace Filter Axis Profile
open scoped InnerProductSpace ComplexConjugate Topology ContDiff
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2200


/-- The generator applied to a fixed test is uniformly bounded, for all
bounded smooth lapses and all clocks in the band, even without a span
restriction. The constant is allowed to depend on the polynomial. -/
theorem generator_bound (m : ℝ) (q : P) (K : Band) (M : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ x : Sample K M, ‖embed (generator m (rate x.r x.σ) q)‖ ≤ B := by
  have a := (Tracks.constant (X := Sample K M) q).apply_generator m (Sample.rates K M)
  obtain ⟨U,hU,b⟩ := (a.pairing a).bound
  refine ⟨U+1,by positivity,fun x => ?_⟩
  have z : ‖embed (generator m (rate x.r x.σ) q)‖ ^ 2 ≤ U := by
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),embed_inner]
    exact (Complex.re_le_norm _).trans (b x)
  nlinarith [sq_nonneg (‖embed (generator m (rate x.r x.σ) q)‖ - 1)]

variable {m c : ℝ} {Ψ : R → Space} {F : R → P} {σ r : R}

def tested (q : P) (Ψ : R → Space) (σ r : R) : ℂ :=
  _root_.deriv (fun t : ℝ => ⟪embed q,Ψ (σ + t • r)⟫_ℂ) 0

theorem Section.tested_deriv (h : Section F) (q : P) (σ r : R) :
    tested q (fun τ => embed (F τ)) σ r = ⟪embed q, derivative F σ r⟫_ℂ := by
  have a := (hasDerivAt_const (0:ℝ) (embed q)).inner ℂ (h.has_deriv σ r)
  simpa only [inner_zero_left, add_zero] using a.deriv

def actionError (m : ℝ) (q : P) (Ψ : R → Space) (F : R → P) (σ r : R) :=
  ⟪embed q, embed (generator m (rate r σ) (F σ))⟫_ℂ -
    ⟪embed (generator m (rate r σ) q), Ψ σ⟫_ℂ

theorem action_error (m : ℝ) (q : P) (Ψ : R → Space) (F : R → P) (σ r : R) :
    ‖actionError m q Ψ F σ r‖ ≤
      ‖embed (generator m (rate r σ) q)‖ * ‖embed (F σ) - Ψ σ‖ := by
  rw [actionError,←generator_symmetric,←inner_sub_right]
  exact norm_inner_le_norm _ _

theorem tested_identity (u : Solution m c Ψ) (h : Section F)
    (hσ : Profile.Positive σ) (r : R) (q : P) :
    tested q (fun τ => embed (F τ)) σ r - tested q Ψ σ r =
      Complex.I / (c:ℂ) * (⟪embed q,residual m c F σ r⟫_ℂ - actionError m q Ψ F σ r) := by
  rw [h.tested_deriv,tested,(u.weak σ hσ r q).deriv,residual,inner_add_right,
    inner_smul_right,actionError]
  rw [show ∀ a b d : ℂ, a+b-(b-d) = a+d from fun _ _ _ => by ring]
  have hc : (c:ℂ) ≠ 0 := by exact_mod_cast u.speed
  have e : Complex.I / (c:ℂ) * (-Complex.I * (c:ℂ)) = 1 := by
    field_simp
    simp
  rw [mul_add,←mul_assoc,e]
  ring

theorem tested_error (u : Solution m c Ψ) (h : Section F)
    (hσ : Profile.Positive σ) (r : R) (q : P) :
    ‖tested q (fun τ => embed (F τ)) σ r - tested q Ψ σ r‖ ≤
      ‖Complex.I/(c:ℂ)‖ * (‖embed q‖ * ‖residual m c F σ r‖ + ‖actionError m q Ψ F σ r‖) := by
  rw [tested_identity u h hσ r q,norm_mul]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    (add_le_add (norm_inner_le_norm _ _) le_rfl)) (norm_nonneg _)

#print axioms generator_bound
#print axioms action_error
#print axioms tested_identity
#print axioms tested_error
end ADM.Quantum.HalfFock.Oscillator.Approx
