import SliceContinuousUniform
import SliceContinuousGeometryRows
import SliceContinuousMetric

/-! # The rank-one part of a continuum generator action -/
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


def Admissible (F : Ω → Frame) (A : Surface) : Prop :=
  Regular site V A ∧ jet A 0 ∈ Multi.common F

def Along (Ψ : Surface → E) (A : Surface) (U : Ω → Surface) (p : C(Ω,ℝ)) (v : E) : Prop :=
  ∀ ξ, HasDerivAt (fun t => Ψ (line A (U ξ) t)) (p ξ • v) 0

def mark (a : V) (μ : V →L[ℝ] ℝ) (v : E) (A : Surface) : E :=
  μ (A 0 - a) • v

/-- Evaluation rules for histories whose directional derivatives factor as p(ξ) v.
K is the unit lapse, L is the linear lapse l and R uses their actual bracket.
The on-site correction B may depend on the surface. It is multiplied by the
lapse at the site, so it vanishes for L. No commutator is assumed. -/
structure Acts (F : Ω → Frame) (D : Readout Ω E) (l : Cov) (h : ℝ) (B : Surface → Op E)
    (𝒟 : Submodule ℂ (Surface → E)) (K L R : Module.End ℂ ↥𝒟) : Prop where
  probe : ∀ a μ (v : E), mark a μ v ∈ 𝒟
  unit : ∀ (Ψ : ↥𝒟) A, Admissible F A → ∀ p v,
    Along Ψ.val A (fun ξ => deform (F ξ) 1 0 A) p v →
      (K Ψ).val A = (-Complex.I * (h:ℂ)) • D.avg p v + B A (Ψ.val A)
  pulse : ∀ (Ψ : ↥𝒟) A, Admissible F A → ∀ p v,
    Along Ψ.val A (fun ξ => deform (F ξ) l 0 A) p v →
      (L Ψ).val A = (-Complex.I * (h:ℂ)) • D.avg p v
  raised : ∀ (Ψ : ↥𝒟) A, Admissible F A → ∀ p v,
    Along Ψ.val A (fun ξ => compose (F ξ) 1 0 l 0 A) p v →
      (R Ψ).val A = (h:ℂ)^2 • D.avg p v

abbrev Acts.center (α : Acts F D l h B 𝒟 K L R) (a : V) (μ : V →L[ℝ] ℝ) (v : E) : ↥𝒟 :=
  ⟨mark a μ v,α.probe a μ v⟩

omit [CompleteSpace E] in
theorem mark_deriv (a : V) (μ : V →L[ℝ] ℝ) (v : E) (A U : Surface) :
    HasDerivAt (fun t => mark a μ v (line A U t)) (μ (U 0) • v) 0 := by
  have h₁ : HasDerivAt (fun t => line A U t 0 - a) (U 0) 0 := by
    simpa only [line_apply,one_smul] using
      (((hasDerivAt_id' (0:ℝ)).smul_const (U 0)).const_add (A 0)).sub_const a
  exact (μ.hasFDerivAt.comp_hasDerivAt 0 h₁).smul_const v
#print axioms mark_deriv

end ContinuousMeter

end ADM.Slice
