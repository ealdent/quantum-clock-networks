import SliceExclusion
import SliceWeakIntegral

/-! # Exact covariance of spatially restricted weak integrals -/
noncomputable section
namespace ADM.Slice
open Filter Set MeasureTheory Pair
open scoped Topology Pointwise
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1200000
open scoped InnerProductSpace
open TopologicalSpace
attribute [local instance] cell_finite
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {U : ℝ → Op E} {F H : X → Op E} {a : X → ℝ} {t r e : ℝ} {A : Set ℝ}
  {G : Pair.Field E} {g : ℝ → X → Block E}

/-- A time-dependent local representative of the conjugated launch field
is needed only almost everywhere in space, separately for each fit time. -/
structure PatchAt (G : Pair.Field E) (g : ℝ → X → Block E)
    (U : ℝ → Op E) (F : X → Op E) (t : ℝ) : Prop where
  box : OnBox G g t
  graphs : ∃ f, GraphLaw f t G
  localize : ∃ H, LocalRead (jointReads G g) t H ∧
    ∀ᵐ x ∂cell, H x = U (-t) * F x * U t

/-- The same geometric system represents every region indicator. -/
theorem PatchAt.indicator (h : PatchAt G g U F t) (s : Set X) :
    PatchAt G g U (s.indicator F) t := by
  obtain ⟨H,hH,he⟩ := h.localize
  refine ⟨h.box,h.graphs,s.indicator H,?_,?_⟩
  · intro x hx b hb
    by_cases hs : x ∈ s
    · rw [Set.indicator_of_mem hs]
      exact hH x hx b hb
    rw [Set.indicator_of_notMem hs]
    exact Commute.zero_left _
  filter_upwards [he] with x hx
  by_cases hs : x ∈ s
  · simp only [Set.indicator_of_mem hs,hx]
  simp only [Set.indicator_of_notMem hs,mul_zero,zero_mul]

private theorem unitary_norm_le_one (hu : GroupLaw U) (s : ℝ) : ‖U s‖ ≤ 1 := by
  refine (U s).opNorm_le_bound zero_le_one fun x => ?_
  rw [one_mul,norm_eq_sqrt_re_inner (𝕜:=ℂ) (U s x),hu.inner,← norm_eq_sqrt_re_inner]

theorem WeakDensity.transport (h : WeakDensity cell F a) (hu : GroupLaw U)
    (he : ∀ᵐ x ∂cell, H x = U (-t) * F x * U t) :
    WeakDensity cell H a := by
  refine ⟨fun v => ?_,?_,h.integrable,h.square⟩
  · refine ((U (-t)).continuous.comp_aestronglyMeasurable (h.measurable (U t v))).congr ?_
    filter_upwards [he] with x hx
    rw [hx]
    rfl
  filter_upwards [he,h.bound] with x hx hb
  rw [hx]
  calc
    _ ≤ ‖U (-t) * F x‖ * ‖U t‖ := norm_mul_le _ _
    _ ≤ ‖U (-t) * F x‖ * 1 :=
      mul_le_mul_of_nonneg_left (unitary_norm_le_one hu _) (norm_nonneg _)
    _ ≤ 1 * ‖F x‖ := by
      rw [mul_one]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (unitary_norm_le_one hu _) (norm_nonneg _))
    _ ≤ _ := by rwa [one_mul]

variable [CompleteSpace E]

theorem WeakDensity.transport_mean (h : WeakDensity cell F a) (hu : GroupLaw U)
    (he : ∀ᵐ x ∂cell, H x = U (-t) * F x * U t) {s : Set X} :
    ((h.transport hu he).restrict s).mean = U (-t) * (h.restrict s).mean * U t := by
  ext v
  rw [mean_apply,ContinuousLinearMap.mul_apply _ (U t),WeakDensity.left]
  exact integral_congr_ae ((ae_restrict_of_ae he).mono fun _ hx => DFunLike.congr_fun hx v)

/-- The spatial patch mean evolves exactly. No separate slice integrability
or measurability of the representative at the second instant is needed. -/
theorem PatchAt.mean (p : PatchAt G g U F t) (hu : GroupLaw U)
    (h : WeakDensity cell F a) {s : Set X} (hs : MeasurableSet s) :
    WeakFits G g t (U (-t) * (h.restrict s).mean * U t) := by
  obtain ⟨H,hH,he⟩ := p.localize
  rw [← h.transport_mean hu he]
  exact WeakFits.patch p.box p.graphs hH (h.transport hu he) hs

theorem PatchAt.fixed_mean (hu : GroupLaw U) (hm : ¬ Attains U r e)
    (h : WeakDensity cell F a) (hs : ∀ᵐ x ∂cell, IsSelfAdjoint (F x))
    (hA : 0 < volume A) (hp : ∀ t ∈ A, PatchAt G g U F t)
    {s : Set X} (hmS : MeasurableSet s) (t : ℝ) :
    Commute (h.restrict s).mean (U t) := by
  have ho := hu.orbits ((h.restrict s).mean_selfAdjoint (ae_restrict_of_ae hs))
  have hq := ho.quiet_weak_on hu hA (fun t ht => (hp t ht).mean hu h hmS)
  have hfix := ho.freeze hu hm hq t
  have hi := ho.inter t
  rw [hfix] at hi
  exact hi.symm

#print axioms PatchAt.indicator
#print axioms WeakDensity.transport
#print axioms WeakDensity.transport_mean
#print axioms PatchAt.mean
#print axioms PatchAt.fixed_mean
end ADM.Slice
