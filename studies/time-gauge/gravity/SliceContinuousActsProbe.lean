import SliceContinuousActsLine

/-! # The inner generators and the right-hand side on centered probes -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace ContinuousMeter
open Pair
open Sample.Binary (site inclined inclined_jet inclined_good inclined_origin)
variable {Ω E : Type} [TopologicalSpace Ω] [CompactSpace Ω] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E] {D : Readout Ω E} {F : Ω → Frame}
  {A U : Surface} {Z z : Jet} {e : V} {l : Cov} {r : Tilt Ω}
  {h : ℝ} {B : Surface → Op E} {𝒟 : Submodule ℂ (Surface → E)}
  {K L R : Module.End ℂ ↥𝒟} {μ : V →L[ℝ] ℝ} {v : E}


variable (α : Acts F D l h B 𝒟 K L R)
include α

theorem Acts.unit_mark (H : SmoothFamily F) (ha : Admissible F A)
    (he : A 0 = Z.1) (μ : V →L[ℝ] ℝ) (v : E) :
    (K (α.center Z.1 μ v)).val A =
      (-Complex.I * (h:ℂ)) • D.avg (N F μ (jet A 0)) v := by
  rw [α.unit _ A ha (N F μ (jet A 0)) v]
  · simp [mark,he]
  intro ξ
  rw [H.N_apply μ ha.2]
  simpa only [deform,Pi.one_apply,Pi.zero_apply,map_zero,add_zero,one_smul]
    using mark_deriv Z.1 μ v A (deform (F ξ) 1 0 A)

theorem Acts.pulse_mark (ha : Admissible F A) (a : V) (μ : V →L[ℝ] ℝ) (v : E) :
    (L (α.center a μ v)).val A = 0 := by
  rw [α.pulse _ A ha 0 v]
  · simp
  intro ξ
  simpa only [deform,ContinuousMap.zero_apply,Pi.zero_apply,map_zero,zero_smul,add_zero]
    using mark_deriv a μ v A (deform (F ξ) l 0 A)

theorem Acts.right_mark (hz : Z ∈ Multi.common F) {w : C(Ω,ℝ)}
    (hw : ∀ ξ, μ (Z.2 ((F ξ).up Z l)) = w ξ) (v : E) :
    (R (α.center Z.1 μ v)).val (inclined Z) = (h:ℂ)^2 • D.avg w v := by
  refine α.raised _ _ (Admissible.incline hz) w v ?_
  intro ξ
  rw [← hw,← raised_origin]
  exact mark_deriv Z.1 μ v (inclined Z) (compose (F ξ) 1 0 l 0 (inclined Z))

theorem Acts.first_mark (H : SmoothFamily F) (hz : Z ∈ Multi.common F)
    (μ : V →L[ℝ] ℝ) (v : E) :
    (K (L (α.center Z.1 μ v))).val (inclined Z) = 0 := by
  have hA := Admissible.incline hz
  rw [α.unit _ _ hA 0 v]
  · simp [α.pulse_mark hA]
  intro ξ
  have hu := (inclined_good (hz ξ)).deform (regular_one site) (regular_zero site)
  rw [ContinuousMap.zero_apply,zero_smul]
  refine (hasDerivAt_const (0:ℝ) (0:E)).congr_of_eventuallyEq ?_
  filter_upwards [admissible_line H hA hu] with t ht
  exact α.pulse_mark ht Z.1 μ v
#print axioms Acts.unit_mark
#print axioms Acts.pulse_mark
#print axioms Acts.right_mark
#print axioms Acts.first_mark

end ContinuousMeter

end ADM.Slice
