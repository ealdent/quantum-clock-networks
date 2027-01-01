import ConeWKBUniform
import ConeReadProduct

/-! # From the Hilbert-space error to a probability error

The density used for the clock extends directly to noncompact L² slices.
Normalization costs at most another copy of the L² error. -/
noncomputable section
namespace ADM.Cone.Volume.WKB
open KG.Observe Set MeasureTheory Filter
set_option maxHeartbeats 900000

variable {u w : ℝ → ℂ} {S : Set ℝ}

theorem trace_norm (hu : MemLp u 2 (volume : Measure ℝ)) :
    ‖hu.toLp u‖^2 = mass u := by
  rw [H_norm_sq,mass]
  apply integral_congr_ae
  filter_upwards [hu.coeFn_toLp] with x hx
  rw [hx]

theorem sq_integrable (hu : MemLp u 2 (volume : Measure ℝ)) :
    Integrable (fun x => ‖u x‖^2) :=
  (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu

theorem position_apply (hu : MemLp u 2 (volume : Measure ℝ)) (hm : 0 < mass u)
    (hs : MeasurableSet S) :
    Read.position u S = ENNReal.ofReal ((∫ x in S, ‖u x‖^2) / mass u) := by
  have hi : Integrable (fun x => ‖u x‖^2 / mass u) (volume.restrict S) :=
    ((sq_integrable hu).div_const (mass u)).integrableOn
  rw [Read.position, withDensity_apply _ hs, ← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun x => div_nonneg (sq_nonneg _) hm.le), integral_div]

theorem position_probability (hu : MemLp u 2 (volume : Measure ℝ)) (hm : 0 < mass u) :
    IsProbabilityMeasure (Read.position u) := by
  refine ⟨?_⟩
  rw [position_apply hu hm MeasurableSet.univ, setIntegral_univ]
  change ENNReal.ofReal (mass u / mass u) = 1
  rw [div_self hm.ne', ENNReal.ofReal_one]

def projected (hu : MemLp u 2 (volume : Measure ℝ)) (hs : MeasurableSet S) : H :=
  (hu.indicator hs).toLp (S.indicator u)

theorem projected_norm (hu : MemLp u 2 (volume : Measure ℝ)) (hs : MeasurableSet S) :
    ‖projected hu hs‖^2 = ∫ x in S, ‖u x‖^2 := by
  rw [projected, trace_norm, mass, ← integral_indicator hs]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by by_cases hx : x ∈ S <;> simp [hx]

theorem projected_le (hu : MemLp u 2 (volume : Measure ℝ)) (hs : MeasurableSet S) :
    ‖projected hu hs‖ ≤ ‖hu.toLp u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [projected_norm, trace_norm, mass]
  exact setIntegral_le_integral (sq_integrable hu) (Eventually.of_forall fun x => sq_nonneg _)

theorem projected_sub_le (hu : MemLp u 2 (volume : Measure ℝ))
    (hw : MemLp w 2 (volume : Measure ℝ)) (hs : MeasurableSet S) :
    |‖projected hu hs‖ - ‖projected hw hs‖| ≤ ‖hu.toLp u - hw.toLp w‖ := by
  have he : projected hu hs - projected hw hs = projected (hu.sub hw) hs := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (projected hu hs) (projected hw hs),
      (hu.indicator hs).coeFn_toLp, (hw.indicator hs).coeFn_toLp,
      ((hu.sub hw).indicator hs).coeFn_toLp] with x h₁ h₂ h₃ h₄
    rw [h₁,Pi.sub_apply]
    unfold projected
    rw [h₂,h₃,h₄]
    by_cases hx : x ∈ S <;> simp [hx]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [he, ← MemLp.toLp_sub]
  exact projected_le _ _

theorem position_ratio (hu : MemLp u 2 (volume : Measure ℝ)) (hm : 0 < mass u)
    (hs : MeasurableSet S) :
    (Read.position u).real S = (‖projected hu hs‖ / ‖hu.toLp u‖)^2 := by
  rw [measureReal_def, position_apply hu hm hs, ENNReal.toReal_ofReal
    (div_nonneg (integral_nonneg fun x => sq_nonneg _) hm.le), div_pow,
    trace_norm,projected_norm]

private theorem ratio_error {a b z d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (haz : a ≤ z) (hb₁ : b ≤ 1) (hz : 0 < z) (he : |z-1| ≤ d) (hd : |a-b| ≤ d) :
    |(a/z)^2 - b^2| ≤ 4*d := by
  have hp := div_nonneg ha hz.le
  have hq := (div_le_one hz).mpr haz
  have hh : |a/z-a| ≤ d := by
    rw [show a/z-a = (a/z)*(1-z) by field_simp, abs_mul, abs_of_nonneg hp, abs_sub_comm]
    exact (mul_le_of_le_one_left (abs_nonneg _) hq).trans he
  have hr : |a/z-b| ≤ 2*d := by linarith [abs_sub_le (a/z) a b]
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg hp hb)]
  nlinarith [mul_le_mul_of_nonneg_left (show a/z+b ≤ 2 by linarith) (abs_nonneg (a/z-b))]

theorem position_stability (hu : MemLp u 2 (volume : Measure ℝ))
    (hw : MemLp w 2 (volume : Measure ℝ)) (hn : mass w = 1)
    {d : ℝ} (he : ‖hu.toLp u - hw.toLp w‖ ≤ d) (hd : d < 1) :
    0 < mass u ∧ ∀ S, MeasurableSet S →
      |(Read.position u).real S - (Read.position w).real S| ≤ 4*d := by
  have ho : ‖hw.toLp w‖ = 1 := by
    have heq := (trace_norm hw).trans hn
    nlinarith [norm_nonneg (hw.toLp w)]
  have hb := (abs_norm_sub_norm_le (hu.toLp u) (hw.toLp w)).trans he
  rw [ho] at hb
  have hz : 0 < ‖hu.toLp u‖ := by linarith [(abs_le.mp hb).1]
  have hm : 0 < mass u := by rw [← trace_norm hu]; positivity
  refine ⟨hm, fun S hs => ?_⟩
  rw [position_ratio hu hm hs, position_ratio hw (by rw [hn]; norm_num) hs, ho, div_one]
  exact ratio_error (norm_nonneg _) (norm_nonneg _) (projected_le hu hs)
    ((projected_le hw hs).trans_eq ho) hz hb ((projected_sub_le hu hw hs).trans he)

#print axioms position_probability
#print axioms projected_sub_le
#print axioms position_stability
end ADM.Cone.Volume.WKB
