import ModularTime.BandState
noncomputable section
namespace ModularTime.Alarm
open MeasureTheory Set Real Filter
open scoped Topology

open scoped InnerProductSpace ComplexConjugate
open SpectrumTest

namespace Band

variable {μ ν : Measure ℝ} {p : ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem flat_sq (m : μ.real univ = p*(1-p)) :
    ⟪flat (extend μ p),flat (extend μ p)⟫_ℂ = p := by
  rw [L2.inner_def]
  refine (integral_congr_ae (g := fun _ => (1:ℂ)) ?_).trans ?_
  · filter_upwards [flat_crd (ν := extend μ p)] with x a
    rw [a,RCLike.inner_apply,map_one,mul_one]
  rw [extend_int (integrable_const _),integral_const,Complex.real_smul,m,Complex.ofReal_mul,
    Complex.ofReal_sub,Complex.ofReal_one]
  ring

theorem autocorrelation (μ : Measure ℝ) [IsFiniteMeasure μ] (p t : ℝ) :
    ⟪flat (extend μ p),flow (extend μ p) t (flat (extend μ p))⟫_ℂ =
      (p:ℂ)^2 + ∫ x, phase t x ∂μ := by
  rw [L2.inner_def]
  refine (integral_congr_ae (g := phase t) ?_).trans ?_
  · filter_upwards [flat_crd (ν := extend μ p),flow_apply t (flat (extend μ p))] with x a b
    rw [b,a,RCLike.inner_apply,map_one,mul_one,mul_one]
  have ok : Integrable (phase t) μ :=
    Integrable.of_bound (bound μ t).cont.aestronglyMeasurable 1 (bound μ t).unit
  rw [extend_int ok,show phase t 0 = 1 by simp [phase],mul_one]

def test (ν : Measure ℝ) [IsFiniteMeasure ν] (p : ℝ) : Space ν →L[ℂ] Space ν :=
  (p:ℂ)⁻¹ • (innerSL ℂ (flat ν)).smulRight (flat ν)

theorem test_apply (p : ℝ) (v : Space ν) :
    test ν p v = ((p:ℂ)⁻¹ * ⟪flat ν,v⟫_ℂ) • flat ν := by
  rw [← smul_smul]
  rfl

theorem test_sq (m : μ.real univ = p*(1-p)) (h : 0 < p) (v : Space (extend μ p)) :
    test (extend μ p) p (test (extend μ p) p v) = test (extend μ p) p v := by
  rw [test_apply,test_apply,inner_smul_right,flat_sq m]
  congr 1
  have pn : (p:ℂ) ≠ 0 := by exact_mod_cast h.ne'
  field_simp

theorem test_self (p : ℝ) (v w : Space ν) :
    ⟪test ν p v,w⟫_ℂ = ⟪v,test ν p w⟫_ℂ := by
  rw [test_apply,test_apply,inner_smul_left,inner_smul_right,map_mul,map_inv₀,
    Complex.conj_ofReal,inner_conj_symm]
  ring

theorem test_ground (d : ∀ᵐ x ∂μ, x ≠ 0) (h : 0 < p) :
    test (extend μ p) p (ground (extend μ p) p) = flat (extend μ p) := by
  rw [test_apply,overlap d h,inv_mul_cancel₀ (show (p:ℂ) ≠ 0 by exact_mod_cast h.ne'),one_smul]

def clock (b : InBand μ) (d : ∀ᵐ x ∂μ, x ≠ 0) (m : μ.real univ = p*(1-p)) (h : 0 < p) :
    Device (Space (extend μ p)) where
  g := ground (extend μ p) p
  unit := ground_norm d h
  P := test _ p
  proj := test_sq m h
  sym := test_self p
  U := flow _
  law := law
  origin := origin
  steady t := fixed t p
  path v := continuous_iff_continuousAt.mpr fun s => (equation (extend_band b p) s v).continuousAt

theorem first (b : InBand μ) (d : ∀ᵐ x ∂μ, x ≠ 0) (m : μ.real univ = p*(1-p)) (h : 0 < p) :
    (clock b d m h).p = p := by
  change ‖test (extend μ p) p (ground (extend μ p) p)‖^2 = _
  rw [test_ground d h,← inner_self_eq_norm_sq (𝕜 := ℂ),flat_sq m,
    RCLike.re_to_complex,Complex.ofReal_re]

theorem observed (b : InBand μ) (d : ∀ᵐ x ∂μ, x ≠ 0) (m : μ.real univ = p*(1-p)) (h : 0 < p) :
    (clock b d m h).Spectral μ := by
  have r (t : ℝ) : ⟪(clock b d m h).v,(clock b d m h).U t (clock b d m h).v⟫_ℂ =
      (p:ℂ)^2 + ∫ x, phase t x ∂μ := by
    rw [show (clock b d m h).v = flat (extend μ p) from test_ground d h]
    exact autocorrelation _ _ _
  have ok (t : ℝ) : Integrable (phase t) μ :=
    Integrable.of_bound (bound μ t).cont.aestronglyMeasurable 1 (bound μ t).unit
  constructor
  · intro t
    rw [first,r,← Complex.ofReal_pow,Complex.add_re,Complex.ofReal_re,← RCLike.re_to_complex,
      ← integral_re (ok t),even]
    congr 1
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    change (phase t x).re = cos (x*t)
    rw [phase,Complex.exp_ofReal_mul_I_re,mul_comm]
  intro t
  rw [r,← Complex.ofReal_pow,Complex.add_im,Complex.ofReal_im,zero_add,← RCLike.im_to_complex,
    ← integral_im (ok t),odd]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  change (phase t x).im = sin (x*t)
  rw [phase,Complex.exp_ofReal_mul_I_im,mul_comm]

end Band
end ModularTime.Alarm

