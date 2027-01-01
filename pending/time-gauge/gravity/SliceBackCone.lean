import SliceCausal
import SliceControl

/-! # The shrinking contact volume in the integration order needed for a fixed test -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open MeasureTheory Pair
open scoped Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {G : Pair.Field E} {g : ℝ → X → Block E} {f : Frame} {t s : ℝ}
  {F H : X → Op E} {Y : ℝ → Op E} {y : Op E} {b m : ℝ}

abbrev cell := volume.restrict slopeBox

theorem cell_finite : IsFiniteMeasure cell :=
  ⟨by rw [cell, Measure.restrict_apply_univ]
      exact (show IsCompact slopeBox from isCompact_Icc).measure_lt_top⟩

theorem gap_swap {x y : X} (h : b < ConeGraph.gap x y) : b < ConeGraph.gap y x := by
  obtain ⟨i,h₁|h₂⟩ := ConeGraph.gap_gt_iff.mp h
  · rw [abs_sub_comm] at h₁
    exact ConeGraph.gap_gt_iff.mpr ⟨i,.inl h₁⟩
  · rw [abs_sub_comm] at h₂
    exact ConeGraph.gap_gt_iff.mpr ⟨i,.inr h₂⟩

theorem GraphLaw.reverse (c : GraphLaw f t G) (ht : OnBox G g t) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, OnBox G g s → ∀ {F H : X → Op E},
      LocalRead (jointReads G g) t F → LocalRead (jointReads G g) s H →
      ContactSets cell cell H F (C * |s - t|^3) := by
  obtain ⟨B,hB,hcone⟩ := c.cone
  refine ⟨(2*π / Real.sqrt 2)^3 * B^3, by positivity, ?_⟩
  intro s hs F H hF hH
  rw [mul_assoc,← mul_pow]
  apply contact_of_cone (by positivity)
  intro y hy x hx hgap
  exact (hF.commute hH hx hy (ht.joint hs hx hy
    (hcone s x hx y hy (gap_swap hgap) (ht.symmetric x hx) (hs.symmetric y hy)))).symm

/-- Basic observations are smears of locally generated operators.
The weight involves only the spatial integral of the norm. -/
def BasicRead (G : Pair.Field E) (g : ℝ → X → Block E) (t : ℝ)
    (Y : Op E) (w : ℝ) :=
  ∃ F, LocalRead (jointReads G g) t F ∧ Integrable F cell ∧
    Y = (∫ x, F x ∂cell) ∧ w = (∫ x, ‖F x‖ ∂cell)^2

/-- Finite comparison with bounded local smears at the selected instant. -/
def Realized (G : Pair.Field E) (g : ℝ → X → Block E) (t : ℝ) (Y : Op E) :=
  ∃ L, Controlled (BasicRead G g t) Y L

theorem Realized.mean (hF : LocalRead (jointReads G g) t F) (hi : Integrable F cell) :
    Realized G g t (∫ x, F x ∂cell) :=
  ⟨_,Controlled.atom (R:=BasicRead G g t) ⟨F,hF,hi,rfl,rfl⟩ (sq_nonneg _)⟩
#print axioms cell_finite
#print axioms gap_swap
#print axioms GraphLaw.reverse
#print axioms Realized.mean

end ADM.Slice
