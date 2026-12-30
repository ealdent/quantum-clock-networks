import ModularTime.WindingGood
import ModularTime.MismatchFilter

noncomputable section
namespace ModularTime.Windings
open Real

open MeasureTheory Filter SpectrumTest
variable {t B h ρ u v w d : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]

def entry (μ : Measure ℝ) (u : ℝ) := ∫ f, C (f*u) ∂μ

theorem cint (μ : Measure ℝ) [IsProbabilityMeasure μ] (u : ℝ) :
    Integrable (fun f => C (f*u)) μ := by
  refine Integrable.of_bound (Continuous.aestronglyMeasurable ?_) 1 ?_
  · unfold C; fun_prop
  · exact Eventually.of_forall (fun _ => by rw [Real.norm_eq_abs]; exact bc _)

theorem obstruction (s : Scale t B ρ h)
    (da : |entry μ d| ≤ 1/8) (db : |entry μ (d-u)| ≤ 1/8)
    {A : ℝ → ℝ} (ha : Integrable A μ) (nz : ∀ᵐ f ∂μ, 0 ≤ A f)
    (test : ∀ᵐ f ∂μ, A f < 1 → good t B h u v d f) :
    1/8 < ∫ f, A f ∂μ := by
  by_contra! mean
  have ex : ∃ f, good t B h u v d f := by
    by_contra! neg
    have : (1:ℝ) ≤ ∫ f, A f ∂μ := by
      simpa using integral_mono_ae (integrable_const (1:ℝ)) ha (by
        filter_upwards [test] with f hf
        exact le_of_not_gt (fun z => neg f (hf z)))
    linarith
  obtain ⟨g,G⟩ := ex
  obtain ⟨y,q,r⟩ := anchor s G
  have lo : |entry μ y| ≤ 1/8 := by rcases q with rfl|rfl <;> assumption
  have hi : ∀ᵐ f ∂μ, |C (f*y)-C (g*y)| ≤ 1/32+2*A f := by
    filter_upwards [test,nz] with f h1 h2
    rcases lt_or_ge (A f) 1 with m|m
    · exact (cluster s (h1 m) G q).trans (by linarith)
    · exact (abs_sub _ _).trans (by linarith [bc (f*y),bc (g*y)])
  have z := (abs_integral_le_integral_abs (μ := μ) (f := fun f => C (f*y)-C (g*y))).trans
    (integral_mono_ae ((cint μ y).sub (integrable_const (C (g*y)))).abs
      ((integrable_const (1/32:ℝ)).add (ha.const_mul 2)) hi)
  change |∫ f, C (f*y) - C (g*y) ∂μ| ≤ ∫ f, 1/32+2*A f ∂μ at z
  rw [integral_sub (cint μ y) (integrable_const _), integral_add (integrable_const _) (ha.const_mul 2),
    integral_const_mul] at z
  simp at z
  unfold entry at lo
  let a := ∫ f, C (f*y) ∂μ
  have x := abs_sub a (a-C (g*y))
  rw [sub_sub_cancel] at x
  unfold a at x
  linarith

end ModularTime.Windings

