import SliceContinuousActsCross

/-! # The commutator keeps the order of the two readouts -/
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

def Acts.test (Z : Jet) (μ : V →L[ℝ] ℝ) (v : E) : E :=
  ((K*L - L*K - R) (α.center Z.1 μ v)).val (inclined Z)

include α

theorem Acts.reverse_mark (H : SmoothFamily F) (hz : Z ∈ Multi.common F)
    {p u : C(Ω,ℝ)} (hm : ∀ η ξ, μ (fderiv ℝ (F ξ).n Z (0,l.smulRight ((F η).n Z))) =
      p η * u ξ) (v : E) :
    (L (K (α.center Z.1 μ v))).val (inclined Z) =
      (-(h:ℂ)^2) • D.avg p (D.avg u v) := by
  rw [α.pulse _ _ (Admissible.incline hz) _ _ (α.cross_along H hz hm v),
    map_smul,smul_smul]
  congr 1
  linear_combination (h:ℂ)^2 * Complex.I_sq

theorem Acts.bracket (H : SmoothFamily F) (hz : Z ∈ Multi.common F)
    {p u : C(Ω,ℝ)} (hm : ∀ η ξ, μ (fderiv ℝ (F ξ).n Z (0,l.smulRight ((F η).n Z))) =
      p η * u ξ) (hw : ∀ ξ, μ (Z.2 ((F ξ).up Z l)) = (p*u) ξ) (v : E) :
    α.test Z μ v = (-(h:ℂ)^2) • D.defect p u v := by
  change (K (L (α.center Z.1 μ v))).val (inclined Z) -
    (L (K (α.center Z.1 μ v))).val (inclined Z) -
    (R (α.center Z.1 μ v)).val (inclined Z) = _
  rw [α.first_mark H hz,α.reverse_mark H hz hm v,α.right_mark hz hw v]
  simp [Readout.defect,sub_eq_add_neg,add_comm]
#print axioms Acts.reverse_mark
#print axioms Acts.bracket

end ContinuousMeter

end ADM.Slice
