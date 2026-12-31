import SliceConfidenceEventPairs

/-! # Measurable outcomes and binary decisions on windows -/
noncomputable section
namespace ADM.Slice.Confidence.Event
open Filter Set Pair GroupLaw Resolve
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {U : ℝ → Op E} {v x y : E} {B c δ ε T a C s t : ℝ}

/-- The part of a POVM needed for the clock argument. Finite additivity
of the diagonal forms suffices. Nothing is required of nonmeasurable sets. -/
structure Measurement (Ω : Type*) [MeasurableSpace Ω] (E : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] where
  effect : Set Ω → Op E
  total : effect univ = 1
  self : ∀ S, MeasurableSet S → IsSelfAdjoint (effect S)
  positive : ∀ S, MeasurableSet S → ∀ x, 0 ≤ (⟪x,effect S x⟫_ℂ).re
  add : ∀ S T, MeasurableSet S → MeasurableSet T → Disjoint S T → ∀ x,
    (⟪x,effect (S ∪ T) x⟫_ℂ).re = (⟪x,effect S x⟫_ℂ).re + (⟪x,effect T x⟫_ℂ).re

namespace Measurement
variable {Ω : Type*} [MeasurableSpace Ω] (M : Measurement Ω E)

/-- Decoding an arbitrary measurable outcome into a reported time. -/
def decode (f : Ω → ℝ) (hf : Measurable f) : Measurement ℝ E where
  effect S := M.effect (f ⁻¹' S)
  total := by rw [preimage_univ,M.total]
  self _ hs := M.self _ (hf hs)
  positive _ hs := M.positive _ (hf hs)
  add _ _ hs ht h := M.add _ _ (hf hs) (hf ht) (Disjoint.preimage f h)

theorem bound {S : Set Ω} (hs : MeasurableSet S) (x : E) :
    (⟪x,M.effect S x⟫_ℂ).re ≤ ‖x‖^2 := by
  have ha := M.add S Sᶜ hs hs.compl disjoint_compl_right x
  rw [union_compl_self,M.total,ContinuousLinearMap.one_apply,
    show (⟪x,x⟫_ℂ).re = ‖x‖^2 from inner_self_eq_norm_sq (𝕜 := ℂ) _] at ha
  exact le_trans (le_add_of_nonneg_right (M.positive Sᶜ hs.compl x)) ha.symm.le

theorem exclusive {S T : Set Ω} (hs : MeasurableSet S) (ht : MeasurableSet T)
    (h : Disjoint S T) (x : E) :
    (⟪x,M.effect S x⟫_ℂ).re + (⟪x,M.effect T x⟫_ℂ).re ≤ ‖x‖^2 := by
  rw [← M.add S T hs ht h]
  exact M.bound (hs.union ht) x

def test (S : Set Ω) (hs : MeasurableSet S) : Test E where
  effect := M.effect S
  self := M.self S hs
  bounds x := ⟨M.positive S hs x,M.bound hs x⟩

/-- For two disjoint events the first event and its complement implement
a binary decision whose error does not exceed the original average error. -/
theorem decision {S T : Set Ω} (hs : MeasurableSet S) (ht : MeasurableSet T)
    (h : Disjoint S T) (hy : ‖y‖ = 1)
    (hm : 1-ε ≤ (⟪x,M.effect S x⟫_ℂ).re)
    (hn : 1-ε ≤ (⟪y,M.effect T y⟫_ℂ).re) :
    1 - (M.test S hs).accept x + (M.test S hs).accept y ≤ 2*ε := by
  have ha := M.exclusive hs ht h y
  rw [hy,one_pow] at ha
  change 1 - (⟪x,M.effect S x⟫_ℂ).re + (⟪y,M.effect S y⟫_ℂ).re ≤ 2*ε
  linarith only [ha,hm,hn]

theorem overlap {S T : Set Ω} (hs : MeasurableSet S) (ht : MeasurableSet T)
    (h : Disjoint S T) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hm : 1-ε ≤ (⟪x,M.effect S x⟫_ℂ).re)
    (hn : 1-ε ≤ (⟪y,M.effect T y⟫_ℂ).re) :
    ‖⟪x,y⟫_ℂ‖^2 + (max 0 (1-2*ε))^2 ≤ 1 :=
  (M.test S hs).overlap hx hy (M.decision hs ht h hy hm hn)

end Measurement

def interval (δ t : ℝ) := {y : ℝ | |y - t| ≤ δ}

theorem measurable_interval (δ t : ℝ) : MeasurableSet (interval δ t) :=
  (isClosed_le (show Continuous (fun y : ℝ => |y - t|) by fun_prop) continuous_const).measurableSet

theorem disjoint_interval (h : 2*δ < |t-s|) :
    Disjoint (interval δ s) (interval δ t) := by
  refine disjoint_left.mpr fun y hs ht => ?_
  have h' := abs_sub_le t y s
  rw [abs_sub_comm t y] at h'
  exact h.not_ge (h'.trans (by rw [two_mul]; exact add_le_add ht hs))

/-- The fixed measurement reports real values, possibly continuously distributed. -/
def success (M : Measurement ℝ E) (δ t : ℝ) (x : E) :=
  (⟪x,M.effect (interval δ t) x⟫_ℂ).re

def Reads (U : ℝ → Op E) (M : Measurement ℝ E) (v : E) (T δ ε : ℝ) : Prop :=
  ∀ t : ℝ, |t| ≤ T/4 → 1 - ε ≤ success M δ t (U t v)

theorem Reads.pairs {M : Measurement ℝ E} (h : Reads U M v T δ ε)
    (hu : GroupLaw U) (hv : ‖v‖ = 1) : Pairs U v T δ ε := by
  intro s t hs ht hst
  exact ⟨_, M.decision (measurable_interval δ s) (measurable_interval δ t)
    (disjoint_interval hst) ((hu.avg_orbit_norm t v).trans hv) (h s hs) (h t ht)⟩

#print axioms Measurement.decode
#print axioms Measurement.overlap
#print axioms Reads.pairs
end ADM.Slice.Confidence.Event
