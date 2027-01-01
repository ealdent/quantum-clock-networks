import RadiationBands
import Mathlib.MeasureTheory.Function.L2Space

/-!
The one-parameter groups are actual complex linear isometries with inverses
on L², defined on equivalence classes.  Only measurability is needed for
the real dispersion, so the construction covers the unbounded auxiliary energy.
-/

noncomputable section

open Set MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate

namespace Radiation.Spectral

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {h : α → ℝ}

lemma phase_measurable (hh : Measurable h) (t : ℝ) :
    Measurable (fun k => phase (t * h k)) := by
  have hp : Continuous phase := by unfold phase; fun_prop
  exact hp.measurable.comp (measurable_const.mul hh)

lemma mem (hh : Measurable h) (t : ℝ) (ψ : Lp ℂ 2 μ) :
    MemLp (fun k => phase (t * h k) * ψ k) 2 μ := by
  refine (Lp.memLp ψ).congr_norm
    ((phase_measurable hh t).aestronglyMeasurable.mul (Lp.aestronglyMeasurable ψ)) ?_
  exact ae_of_all _ fun k => by simp

def act (hh : Measurable h) (t : ℝ) (ψ : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  (mem hh t ψ).toLp _

lemma act_ae (hh : Measurable h) (t : ℝ) (ψ : Lp ℂ 2 μ) :
    ⇑(act hh t ψ) =ᵐ[μ] fun k => phase (t * h k) * ψ k :=
  (mem hh t ψ).coeFn_toLp

lemma act_norm (hh : Measurable h) (t : ℝ) (ψ : Lp ℂ 2 μ) :
    ‖act hh t ψ‖ = ‖ψ‖ := by
  have he : ∀ᵐ k ∂μ, ‖act hh t ψ k‖ = ‖ψ k‖ := by
    filter_upwards [act_ae hh t ψ] with k hk
    simp [hk]
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (he.mono fun _ h => h.le))
    (Lp.norm_le_norm_of_ae_le (he.mono fun _ h => h.ge))

lemma act_add (hh : Measurable h) (t s : ℝ) (ψ : Lp ℂ 2 μ) :
    act hh (t + s) ψ = act hh t (act hh s ψ) := by
  apply Lp.ext
  filter_upwards [act_ae hh (t+s) ψ, act_ae hh t (act hh s ψ), act_ae hh s ψ]
    with k hk hl hm
  rw [hk, hl, hm, add_mul, phase_add, mul_assoc]

lemma act_zero (hh : Measurable h) (ψ : Lp ℂ 2 μ) : act hh 0 ψ = ψ := by
  apply Lp.ext
  filter_upwards [act_ae hh 0 ψ] with k hk
  simp [hk]

/-- U_h(t) is a unitary operator, for any real measurable spectral function h. -/
def U (hh : Measurable h) (t : ℝ) : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ where
  toFun := act hh t
  invFun := act hh (-t)
  map_add' ψ φ := by
    apply Lp.ext
    filter_upwards [act_ae hh t (ψ + φ), Lp.coeFn_add ψ φ,
      Lp.coeFn_add (act hh t ψ) (act hh t φ), act_ae hh t ψ, act_ae hh t φ]
      with k h1 h2 h3 h4 h5
    change act hh t (ψ + φ) k = (act hh t ψ + act hh t φ) k
    simp only [h1, h2, h3, h4, h5, Pi.add_apply, mul_add]
  map_smul' z ψ := by
    apply Lp.ext
    filter_upwards [act_ae hh t (z • ψ), Lp.coeFn_smul z ψ,
      Lp.coeFn_smul z (act hh t ψ), act_ae hh t ψ] with k h1 h2 h3 h4
    change act hh t (z • ψ) k = (z • act hh t ψ) k
    simp only [h1, h2, h3, h4, Pi.smul_apply, smul_eq_mul]
    ring
  left_inv ψ := by
    rw [← act_add, neg_add_cancel, act_zero]
  right_inv ψ := by
    rw [← act_add, add_neg_cancel, act_zero]
  norm_map' := act_norm hh t

theorem U_ae (hh : Measurable h) (t : ℝ) (ψ : Lp ℂ 2 μ) :
    ⇑(U hh t ψ) =ᵐ[μ] fun k => phase (t * h k) * ψ k :=
  act_ae hh t ψ

theorem U_add (hh : Measurable h) (t s : ℝ) (ψ : Lp ℂ 2 μ) :
    U hh (t + s) ψ = U hh t (U hh s ψ) := act_add hh t s ψ

theorem U_zero (hh : Measurable h) (ψ : Lp ℂ 2 μ) : U hh 0 ψ = ψ := act_zero hh ψ

theorem U_commute {g : α → ℝ} (hh : Measurable h) (hg : Measurable g)
    (t s : ℝ) (ψ : Lp ℂ 2 μ) :
    U hh t (U hg s ψ) = U hg s (U hh t ψ) := by
  apply Lp.ext
  filter_upwards [U_ae hh t (U hg s ψ), U_ae hg s (U hh t ψ),
    U_ae hh t ψ, U_ae hg s ψ] with k h1 h2 h3 h4
  rw [h1, h2, h3, h4, mul_left_comm]

theorem U_matrix (hh : Measurable h) (t : ℝ) (ψ φ : Lp ℂ 2 μ) :
    ⟪ψ, U hh t φ⟫_ℂ = ∫ k, phase (t * h k) * ⟪ψ k, φ k⟫_ℂ ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [U_ae hh t φ] with k hk
  rw [hk, RCLike.inner_apply, RCLike.inner_apply, mul_assoc]

lemma U_weak_continuous (hh : Measurable h) (ψ φ : Lp ℂ 2 μ) :
    Continuous fun t : ℝ => ⟪ψ, U hh t φ⟫_ℂ := by
  simp_rw [U_matrix]
  have hI := L2.integrable_inner (𝕜 := ℂ) ψ φ
  apply continuous_of_dominated (bound := fun k => ‖⟪ψ k, φ k⟫_ℂ‖)
  · exact fun t => (phase_measurable hh t).aestronglyMeasurable.mul hI.aestronglyMeasurable
  · exact fun t => ae_of_all _ fun k => by simp
  · exact hI.norm
  · refine ae_of_all _ fun k => ?_
    unfold phase
    fun_prop

/-- Strong continuity on the full Hilbert space, including states with no energy moment. -/
theorem U_continuous (hh : Measurable h) (φ : Lp ℂ 2 μ) :
    Continuous fun t : ℝ => U hh t φ := by
  have hd (ψ : Lp ℂ 2 μ) : Continuous fun t : ℝ => dist (U hh t φ) ψ := by
    have he (t : ℝ) : dist (U hh t φ) ψ =
        Real.sqrt (‖ψ‖ ^ 2 - 2 * (⟪ψ, U hh t φ⟫_ℂ).re + ‖φ‖ ^ 2) := by
      rw [dist_comm, dist_eq_norm]
      have h := norm_sub_sq (𝕜 := ℂ) ψ (U hh t φ)
      rw [LinearIsometryEquiv.norm_map] at h
      rw [show (⟪ψ, U hh t φ⟫_ℂ).re = RCLike.re ⟪ψ, U hh t φ⟫_ℂ from rfl,
        ← h, Real.sqrt_sq (norm_nonneg _)]
    simp_rw [he]
    exact (continuous_const.sub (continuous_const.mul
      (Complex.continuous_re.comp (U_weak_continuous hh ψ φ))) |>.add continuous_const).sqrt
  apply continuous_iff_continuousAt.mpr
  intro t
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  simpa using (hd (U hh t φ)).continuousAt (x := t) |>.tendsto

end Radiation.Spectral

#print axioms Radiation.Spectral.U
#print axioms Radiation.Spectral.U_ae
#print axioms Radiation.Spectral.U_add
#print axioms Radiation.Spectral.U_zero
#print axioms Radiation.Spectral.U_commute
#print axioms Radiation.Spectral.U_continuous
