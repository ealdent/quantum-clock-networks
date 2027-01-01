import HJSampledTime
import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-! # A common measurement of the unscaled infinite position tower

Only the yes/no operators for measurable events and their complementary
contractions are needed. This covers projection measurements as well as
positive operator measures. The preparation is a unit vector in one space.
-/
noncomputable section
namespace ADM.Quantum.HJ.Flow
open MeasureTheory Set Filter TopologicalSpace
open scoped InnerProductSpace Topology
set_option maxHeartbeats 900000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

structure FixedMeasurement (μ : ℝ → Measure (ℕ → ℝ)) (ψ : ℝ → E) : Prop where
  unit : ∀ t, ‖ψ t‖ = 1
  event : ∀ A : Set (ℕ → ℝ), MeasurableSet A →
    ∃ T : E →L[ℂ] E, (∀ x y, ⟪T x,y⟫_ℂ = ⟪x,T y⟫_ℂ) ∧
      (∀ x, ‖T x‖ ≤ ‖x‖) ∧ (∀ x, ‖x - T x‖ ≤ ‖x‖) ∧
      ∀ t, (⟪ψ t,T (ψ t)⟫_ℂ).re = (μ t A).toReal

private theorem certain {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ ≤ ‖x‖)
    (he : (⟪x,y⟫_ℂ).re = 1) : x = y := by
  have h := @norm_sub_sq ℂ _ _ _ _ x y
  rw [RCLike.re_eq_complex_re, he, hx] at h
  have hh : ‖y‖^2 ≤ 1^2 := by rw [hx] at hy; gcongr
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (x-y)]))

private theorem impossible {x y : E} (hx : ‖x‖ = 1) (hy : ‖x-y‖ ≤ ‖x‖)
    (he : (⟪x,y⟫_ℂ).re = 0) : y = 0 := by
  have h := @norm_sub_sq ℂ _ _ _ _ x y
  rw [RCLike.re_eq_complex_re, he, hx] at h
  have hh : ‖x-y‖^2 ≤ 1^2 := by rw [hx] at hy; gcongr
  exact norm_eq_zero.mp (by nlinarith)

variable {μ : ℝ → Measure (ℕ → ℝ)} {ψ : ℝ → E} {read : (ℕ → ℝ) → ℝ}

theorem FixedMeasurement.orthonormal (h : FixedMeasurement μ ψ) (hm : Measurable read)
    (hl : ∀ t, (μ t).map read = Measure.dirac t) : Orthonormal ℂ ψ := by
  refine ⟨h.unit,fun i j hij => ?_⟩
  obtain ⟨T,sym,c,d,e⟩ := h.event (read ⁻¹' {i}) (hm (measurableSet_singleton _))
  have he (t : ℝ) : (⟪ψ t,T (ψ t)⟫_ℂ).re = (({i} : Set ℝ).indicator (1 : ℝ → ENNReal) t).toReal := by
    rw [e, ← Measure.map_apply hm (measurableSet_singleton _), hl,
      Measure.dirac_apply' t (measurableSet_singleton _)]
  have hi := certain (h.unit i) (c _) (by rw [he]; simp)
  have hj := impossible (h.unit j) (d _) (by rw [he]; simp [Ne.symm hij])
  calc
    _ = ⟪T (ψ i),ψ j⟫_ℂ := congrArg (fun x => ⟪x,ψ j⟫_ℂ) hi
    _ = 0 := by rw [sym, hj, inner_zero_right]

private theorem apart (h : Orthonormal ℂ ψ) {s t : ℝ} (hst : s ≠ t) :
    1 ≤ dist (ψ s) (ψ t) := by
  have e := @norm_sub_sq ℂ _ _ _ _ (ψ s) (ψ t)
  rw [h.1 s,h.1 t,h.2 hst,map_zero] at e
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (ψ s - ψ t)]

theorem not_separable (h : Orthonormal ℂ ψ) : ¬ SeparableSpace E := by
  intro he
  have hn (t : ℝ) := Metric.denseRange_iff.mp (denseRange_denseSeq E) (ψ t) (1/2) (by norm_num)
  choose idx hi using hn
  have hin : Function.Injective idx := by
    intro s t heq
    by_contra hst
    have h' := hi s
    rw [heq] at h'
    linarith [apart h hst, dist_triangle_right (ψ s) (ψ t) (denseSeq E (idx t)), hi t]
  exact (not_countable (α := ℝ)) hin.countable

theorem no_continuity (h : Orthonormal ℂ ψ) (t : ℝ) : ¬ ContinuousAt ψ t := by
  intro hc
  obtain ⟨δ,hd,hh⟩ := Metric.continuousAt_iff.mp hc 1 one_pos
  have e := hh (x := t + δ/2) (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
                                  linarith)
  exact (not_lt.mpr (apart h (by linarith : t + δ/2 ≠ t))) e

theorem tower_obstruction {c : ℝ} (hc : c ≠ 0) {B : ℕ → ℂ} (hd : admissibleData c B)
    {p : ℂ} (hp : p^2 = -1) (hp' : 0 < c*p.im) (hB : Tendsto B atTop (𝓝 p))
    (h : FixedMeasurement (fun t => observations c t B) ψ) :
    Orthonormal ℂ ψ ∧ (¬ SeparableSpace E) ∧ ∀ t, ¬ ContinuousAt ψ t := by
  have ho := h.orthonormal (measurable_time c) (fun t => time_law hc t hd hp hp' hB)
  exact ⟨ho,not_separable ho,no_continuity ho⟩

#print axioms FixedMeasurement.orthonormal
#print axioms not_separable
#print axioms no_continuity
#print axioms tower_obstruction
end ADM.Quantum.HJ.Flow
