import SliceAverage
import SliceBalance

/-! # A bound for both pulses at arbitrary independent averaging scales -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace GroupLaw
open MeasureTheory Pair
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {U : ℝ → Op E} {W R Y : Op E} {c δ r t a b : ℝ} {x y : E}

/-- Both positive scales are independent. This converts a limit into
an inequality that can be applied to successively smoothed states. -/
def Balanced (U : ℝ → Op E) (c : ℝ) (W R : Op E) :=
  ∀ x : ↥(domain U), ∀ δ > 0, ∀ ε > 0,
    avgForm U c (W x.val) δ + avgForm U c (R x.val) ε ≤ 2 * form U c x

omit [CompleteSpace E] in
theorem Balanced.flip (hb : Balanced U c W R) : Balanced U c R W := by
  intro x δ hδ ε hε
  rw [add_comm]
  exact hb x ε hε δ hδ

theorem avgForm_smooth (hu : GroupLaw U) (hl : Lower U c)
    (x : E) (hδ : 0 < δ) (ε : ℝ) :
    avgForm U c (orbitAverage U x ε) δ ≤ avgForm U c x ε := by
  rw [hu.avgForm_eq x c ε]
  exact hu.avgForm_le hl (hu.avg x ε) hδ

theorem avgForm_pair_limit (hu : GroupLaw U) (hw : Pulse W R) (hq : Quiet U W R)
    (x : ↥(domain U)) (c : ℝ) :
    Tendsto (fun ε => avgForm U c (W x.val) ε + avgForm U c (R x.val) ε)
      (𝓝[>] 0) (𝓝 (2 * form U c x)) := by
  have h := (hu.avgForm_balance hw hq x c).add ((hu.avgForm_tendsto c x).const_mul 2)
  simpa only [zero_add,sub_add_cancel] using h

theorem balanced (hu : GroupLaw U) (hl : Lower U c) (hw : Pulse W R) (hq : Quiet U W R) :
    Balanced U c W R := by
  intro x δ hδ ε hε
  have h (z : E) (d : ℝ) : Tendsto (fun a => avgForm U c (orbitAverage U z a) d)
      (𝓝[>] 0) (𝓝 (avgForm U c z d)) :=
    (hu.avgForm_continuous c d).continuousAt.tendsto.comp (orbitAverage_tendsto U hu.joint hu.zero z)
  exact le_of_tendsto_of_tendsto ((h (W x.val) δ).add (h (R x.val) ε))
    (hu.avgForm_pair_limit hw hq x c)
    (Eventually.of_forall fun a => add_le_add (hu.avgForm_smooth hl _ hδ a)
      (hu.avgForm_smooth hl _ hε a))
#print axioms Balanced.flip
#print axioms avgForm_smooth
#print axioms avgForm_pair_limit
#print axioms balanced

end GroupLaw

end ADM.Slice
