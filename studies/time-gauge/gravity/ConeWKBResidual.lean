import ConeWKBPhase

/-! # Forced equation for the difference of the exact and approximate waves

The M² terms cancel against the carrier phase. The entire order M
coefficient is precisely the envelope equation. Both remaining data
in the error estimate have norms independent of M. -/
noncomputable section
namespace ADM.Cone.Volume.WKB
open KG Set Energy
set_option maxHeartbeats 1100000

def difference (M c k : ℝ) (f : Field) : Field :=
  extend (exactWave M c k f) - approx M c (extend f)

def source (M c : ℝ) (f : Field) (p : ℝ × ℝ) :=
  -(phase M c p.1 * dt (dt (extend f)) p)

variable {c k T M V t : ℝ} {f : Field}

theorem difference_eq (M c k : ℝ) (f : Field) (ht : 1 ≤ t) (x : ℝ) :
    difference M c k f (t,x) = error M c k f t x := by
  simp only [difference, Pi.sub_apply, error, approx, extend_eq _ ht]

theorem source_norm (M c : ℝ) (f : Field) (ht : 1 ≤ t) (x : ℝ) :
    ‖source M c f (t,x)‖ = ‖dt (dt f) (t,x)‖ := by
  rw [source, norm_neg, norm_mul, phase_norm, one_mul, extend_dtt f ht]

theorem Envelope.difference_c2 (h : Envelope c k T f) (hm : 0 < M) :
    ContDiff ℝ 2 (difference M c k f) :=
  (extend_c2 (h.physical hm).smooth).sub (approx_c2 M c (extend_c2 h.smooth))

theorem Envelope.source_cont (h : Envelope c k T f) (M : ℝ) :
    Continuous (source M c f) :=
  (((phase_c2 M c).continuous.comp continuous_fst).mul
    (dtt_cont (extend_c2 h.smooth))).neg

theorem Envelope.approx_residual (h : Envelope c k T f) (hm : 0 < M)
    (ht : t ∈ Icc 1 T) (x : ℝ) :
    wdw (speed M) (M*c) (coupling M k) (approx M c (extend f)) (t,x) =
      -source M c f (t,x) := by
  have ha : A (speed M) t = M * (8 / (3*t^2)) := by
    rw [A, speed_sq hm]
    ring
  have hl : L (M*c) (coupling M k) (t,x) =
      (M*c)^2 + M * (2*k^2/3 * inverseArea t * x^2) := by
    unfold L coupling
    ring
  have he := h.eqn t ht x
  have hf := extend_c2 h.smooth
  simp only [wdw, approx_dtt M c hf, approx_dxx M c hf, ha, hl, approx, source,
    neg_neg, extend_eq _ ht.1, extend_dt _ ht.1, extend_dxx _ ht.1, rate,
    Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_mul]
  simp only [Complex.ofReal_mul, Complex.ofReal_pow] at he
  linear_combination (phase M c t * (M:ℂ)) * he

theorem Envelope.error_residual (h : Envelope c k T f) (hm : 0 < M)
    (ht : t ∈ Icc 1 T) (x : ℝ) :
    wdw (speed M) (M*c) (coupling M k) (difference M c k f) (t,x) =
      source M c f (t,x) := by
  have hp := h.physical hm
  have h₁ := extend_c2 hp.smooth
  have h₂ := approx_c2 M c (extend_c2 h.smooth)
  have he : wdw (speed M) (M*c) (coupling M k) (extend (exactWave M c k f)) (t,x) = 0 := by
    rw [wdw, extend_dtt _ ht.1, extend_dxx _ ht.1, extend_eq _ ht.1]
    exact hp.kernel t (zero_lt_one.trans_le ht.1) x
  have ha := h.approx_residual hm ht x
  rw [wdw, difference, sub_dtt h₁ h₂, sub_dxx h₁ h₂, Pi.sub_apply]
  unfold wdw at he ha
  linear_combination he - ha

theorem Envelope.initial_zero (h : Envelope c k T f) (hm : 0 < M) (x : ℝ) :
    difference M c k f (1,x) = 0 := by
  rw [difference_eq _ _ _ _ le_rfl, error, (h.starts hm).value, approx, phase_one, one_mul]
  exact sub_self _

theorem Envelope.initial_dt (h : Envelope c k T f) (hm : 0 < M) (x : ℝ) :
    dt (difference M c k f) (1,x) = -dt f (1,x) := by
  rw [difference, sub_dt (extend_c2 (h.physical hm).smooth) (approx_c2 M c (extend_c2 h.smooth)),
    extend_dt _ le_rfl, (h.starts hm).normal, approx_dt M c (extend_c2 h.smooth),
    phase_one, extend_eq _ le_rfl, extend_dt _ le_rfl, rate, start]
  ring

theorem Envelope.initial_density (h : Envelope c k T f) (hm : 0 < M)
    (a : ℝ → ℝ) (l : Scalar) (x : ℝ) :
    Energy.density a l (difference M c k f) (1,x) = ‖dt f (1,x)‖^2 := by
  have hx : dx (difference M c k f) (1,x) = 0 := by
    rw [dx]
    simp only [h.initial_zero hm]
    exact deriv_const _ _
  simp only [Energy.density, h.initial_zero hm, hx, h.initial_dt hm, norm_neg, norm_zero]
  ring

#print axioms Envelope.approx_residual
#print axioms Envelope.error_residual
#print axioms Envelope.initial_dt
#print axioms Envelope.initial_density
end ADM.Cone.Volume.WKB
