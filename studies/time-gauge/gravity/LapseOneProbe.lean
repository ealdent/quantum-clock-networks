import LapseOneOrbit

/-! # A finite-resolution anti-concentration inequality for one measurement -/
noncomputable section
namespace ADM.LapseShell.One
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open MeasureTheory
set_option maxRecDepth 3500
open Torus TorusSpace
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {s : Study R (Torus.State μ F)} {a d : Ω → ℝ} {l p : R} {c : ℝ}

/-- The probe is between zero and the unfiltered positive charge. -/
def probe (a d : Ω → ℝ) (c : ℝ) (n : ℕ) (z : Ω) :=
  slope (n^2) (a z) * (c * d z)

theorem probe_nonneg (ha : Variable a) (h : ∀ z, 0 ≤ c * d z) (n : ℕ) (z : Ω) :
    0 ≤ probe a d c n z := mul_nonneg (slope_bounds (ha.bound z) _).1 (h z)

theorem probe_int (ha : Variable a) (hi : Integrable d μ) (c : ℝ) (n : ℕ) :
    Integrable (probe a d c n) μ := by
  have h := ((clamp_poly (n^2)).defined ha (hi.const_mul c)).2 0
  unfold weighted at h
  unfold probe
  simpa only [pow_zero,one_mul] using h

theorem Form.bound (O : Form s l p a d) (ha : Variable a) (hd : Integrable d μ)
    (c : ℝ) (n : ℕ) :
    (∫ z, probe a d c n z ∂μ) * n ≤ 4 * |c| * ‖s.velocity l p‖ * ‖s.ψ.val‖ := by
  refine ((O.moments ha hd c).clamped n).trans ?_
  simp_rw [abs_mul,integral_const_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have h := mul_le_mul_of_nonneg_left (row_bound (s.velocity l p) s.ψ.val)
    (by positivity : 0 ≤ 4 * |c|)
  linarith only [h]

theorem summable_ae {f : ℕ → Ω → ℝ} (hp : ∀ n z, 0 ≤ f n z)
    (hi : ∀ n, Integrable (f n) μ) (hs : Summable fun n => ∫ z, f n z ∂μ) :
    ∀ᵐ z ∂μ, Summable fun n => f n z := by
  let g n z := ENNReal.ofReal (f n z)
  have hm (n : ℕ) : AEMeasurable (g n) μ := (hi n).aemeasurable.ennreal_ofReal
  have h : (∫⁻ z, ∑' n, g n z ∂μ) ≠ ⊤ := by
    rw [lintegral_tsum hm]
    have he (n : ℕ) : (∫⁻ z, g n z ∂μ) = ENNReal.ofReal (∫ z, f n z ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal (hi n) (Eventually.of_forall (hp n))).symm
    simp_rw [he]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg (hp n)) hs]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.ennreal_tsum hm) h] with z hz
  exact (ENNReal.summable_toReal hz.ne).congr fun n => ENNReal.toReal_ofReal (hp n z)
#print axioms probe_nonneg
#print axioms probe_int
#print axioms Form.bound
#print axioms summable_ae

end ADM.LapseShell.One
