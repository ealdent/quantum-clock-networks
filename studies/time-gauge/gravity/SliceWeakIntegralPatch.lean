import SliceWeakIntegralFits

/-! # Spatial tests on measurable patches and limits of the resulting readings -/
noncomputable section
namespace ADM.Slice
open Filter Set MeasureTheory Pair
open scoped Topology Pointwise
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1200000
open scoped InnerProductSpace
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {F : α → Op E} {a : α → ℝ} {H : β → Op E} {b : β → ℝ}

namespace WeakDensity
theorem patch (h : WeakDensity μ F a) {s : Set α} (hs : MeasurableSet s) :
    WeakDensity μ (s.indicator F) (s.indicator a) := by
  have e (v : E) : (fun x => s.indicator F x v) = s.indicator (fun x => F x v) := by
    funext x
    by_cases hx : x ∈ s
    · simp only [indicator_of_mem hx]
    · simp only [indicator_of_notMem hx,ContinuousLinearMap.zero_apply]
  have e₂ : (fun x => s.indicator a x ^ 2) = s.indicator (fun x => a x ^ 2) := by
    funext x
    by_cases hx : x ∈ s
    · simp only [indicator_of_mem hx]
    · simp only [indicator_of_notMem hx,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
  refine ⟨fun v => ?_,?_,h.integrable.indicator hs,?_⟩
  · rw [e]
    exact (h.measurable v).indicator hs
  · filter_upwards [h.bound] with x hx
    by_cases hy : x ∈ s
    · simpa only [indicator_of_mem hy] using hx
    · simp only [indicator_of_notMem hy,norm_zero,le_refl]
  · rw [e₂]
    exact h.square.indicator hs

theorem mean_patch [CompleteSpace E] (h : WeakDensity μ F a)
    {s : Set α} (hs : MeasurableSet s) :
    (h.patch hs).mean = (h.restrict s).mean := by
  ext v
  rw [mean_apply,mean_apply,← integral_indicator hs]
  exact integral_congr_ae (Eventually.of_forall fun x => by
    by_cases hx : x ∈ s
    · simp only [indicator_of_mem hx]
    · simp only [indicator_of_notMem hx,ContinuousLinearMap.zero_apply])

end WeakDensity

variable [CompleteSpace E]
theorem WeakFits.patch {G : Pair.Field E} {g : ℝ → X → Block E} {t : ℝ}
    {F : X → Op E} {a : X → ℝ} (hb : OnBox G g t) (hg : ∃ f, GraphLaw f t G)
    (hF : LocalRead (jointReads G g) t F) (h : WeakDensity cell F a)
    {s : Set X} (hs : MeasurableSet s) :
    WeakFits G g t (h.restrict s).mean := by
  rw [← h.mean_patch hs]
  refine mean hb hg ?_ (h.patch hs)
  intro x hx B hc
  by_cases hm : x ∈ s
  · rw [indicator_of_mem hm]
    exact hF x hx B hc
  rw [indicator_of_notMem hm]
  exact Commute.zero_left _

open scoped InnerProductSpace
theorem WeakFits.weak_limit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {G : Pair.Field E} {g : ℝ → X → Block E} {t : ℝ}
    {y : Op E} {L : ℝ} {ι : Type*} {l : Filter ι} [l.NeBot] {P : ι → Op E}
    (hb : OnBox G g t) (hg : ∃ f, GraphLaw f t G)
    (h : ∀ i, Controlled (WeakRead G g t) (P i) L)
    (hy : ∀ u v : E, Tendsto (fun i => ⟪u,P i v⟫_ℂ) l (𝓝 ⟪u,y v⟫_ℂ)) :
    WeakFits G g t y :=
  ⟨hb,hg,L,Controlled.weak_limit h hy⟩

#print axioms WeakDensity.mean_patch
#print axioms WeakFits.patch
#print axioms WeakFits.weak_limit
end ADM.Slice
