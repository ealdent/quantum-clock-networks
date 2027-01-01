import GowdyVolumeCrossingGap

/-! # The compressed effects form a normalized measurement within each orientation -/
noncomputable section
namespace ADM.Gowdy.VolumeCrossing
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory Set VolumeFlow VolumeProp
open scoped InnerProductSpace ENNReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (A : Model E)

variable {S : Set ℝ}
omit [CompleteSpace E] in
theorem orientation_inner (s : Bool) (x y : Kin E) :
    ⟪orientation s x,y⟫_ℂ = ⟪x,orientation s y⟫_ℂ := by
  cases s
  · exact ArealHardy.neg_inner x y
  · exact ArealHardy.pos_inner x y

omit [CompleteSpace E] in
theorem orientation_idem (s : Bool) (x : Kin E) :
    orientation s (orientation s x) = orientation s x := by
  cases s
  · exact ArealWindow.event_idem measurableSet_Iio x
  · exact ArealWindow.event_idem measurableSet_Ioi x

theorem effect_inner (s : Bool) (c : ℝ) (hS : MeasurableSet S) (x y : Kin E) :
    ⟪effect A s c hS x,y⟫_ℂ = ⟪x,effect A s c hS y⟫_ℂ := by
  simp only [effect,ContinuousLinearMap.comp_apply]
  rw [orientation_inner,VolumeSpectral.Family.event_inner,orientation_inner]

theorem effect_univ (s : Bool) (c : ℝ) (x : Kin E) :
    effect A s c MeasurableSet.univ x = orientation s x := by
  simp only [effect,ContinuousLinearMap.comp_apply,VolumeSpectral.Family.event_univ,
    ContinuousLinearMap.id_apply,orientation_idem]

theorem effect_hasSum (s : Bool) (c : ℝ) {ι : Type*} [Countable ι] (U : ι → Set ℝ)
    (hu : ∀ i, MeasurableSet (U i)) (hd : Pairwise fun i j => Disjoint (U i) (U j)) (x : Kin E) :
    HasSum (fun i => effect A s c (hu i) x) (effect A s c (MeasurableSet.iUnion hu) x) :=
  ((crossing A c).event_hasSum U hu hd (orientation s x)).mapL (orientation s)

theorem effect_law (s : Bool) (c : ℝ) (hS : MeasurableSet S) (x : Kin E) :
    (⟪x,effect A s c hS x⟫_ℂ).re = ((crossing A c).μ (orientation s x)).real S := by
  simp only [effect,ContinuousLinearMap.comp_apply]
  rw [← orientation_inner,← (crossing A c).event_norm_sq hS,
    ← inner_self_eq_norm_sq (𝕜 := ℂ),VolumeSpectral.Family.event_inner,
    VolumeSpectral.Family.event_idem]
  rfl

theorem effect_nonneg (s : Bool) (c : ℝ) (hS : MeasurableSet S) (x : Kin E) :
    0 ≤ (⟪x,effect A s c hS x⟫_ℂ).re := by
  rw [effect_law]
  exact ENNReal.toReal_nonneg

theorem sector_law (s : Bool) (c : ℝ) (hS : MeasurableSet S)
    {x : Kin E} (hx : orientation s x = x) :
    (⟪x,effect A s c hS x⟫_ℂ).re = ((crossing A c).μ x).real S := by
  rw [effect_law,hx]

theorem not_sharp [Nontrivial E] (s : Bool) (c b : ℝ) :
    let D := effect A s c (measurableSet_Iic (a := b))
    ∃ x : Kin E, ‖x‖ = 1 ∧ orientation s x = x ∧ D (D x) ≠ D x := by
  obtain ⟨x,hx,hs,hg⟩ := threshold_gap A s c b
  refine ⟨x,hx,hs,?_⟩
  intro h
  rw [h,sub_self,inner_zero_right,Complex.zero_re] at hg
  exact (show 0 < (1 / Real.pi)^2 by positivity).not_ge hg

#print axioms orientation_inner
#print axioms orientation_idem
#print axioms effect_inner
#print axioms effect_univ
#print axioms effect_hasSum
#print axioms effect_law
#print axioms effect_nonneg
#print axioms sector_law
#print axioms not_sharp

end ADM.Gowdy.VolumeCrossing
