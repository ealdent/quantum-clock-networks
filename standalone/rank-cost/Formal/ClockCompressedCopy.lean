import Formal.ClockCompressedIsometry

/-!
An isometric embedding that preserves both state and law transports
arbitrary joint measurements, including all of their coherences.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Compressed
open Readout Resonance Register Offset Apparatus

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z]

open Witness Grouped Reservoir
namespace Copy
variable {q : Reference I} {r : Reference Y} (V : Copy q r)
include V

theorem same_center : q.center = r.center := by
  rw [Reference.center,mean,← mixed_form V.map V.iso,V.intertwine,V.state]
  rfl

theorem same_variance : q.variance = r.variance := by
  rw [Reference.variance,Witness.error,← V.iso,Witness.miss,map_sub,map_smul,
    V.intertwine,V.state,V.same_center]
  rfl

theorem together (u : X × I → ℂ) :
    weight (visit 1 V.map u) = weight u := by
  apply Complex.ofReal_injective
  rw [← dot_self,← dot_self]
  apply extend_dot
  intro x y i j
  rw [visit_product,visit_product,dot_product,dot_product,mixed_form _ V.iso]
  rfl

theorem preserve (G : Operator X) (u : X × I → ℂ) :
    visit 1 V.map (joined G q.law u) = joined G r.law (visit 1 V.map u) := by
  apply extend ((visit 1 V.map).comp (joined G q.law))
    ((joined G r.law).comp (visit 1 V.map))
  intro x y
  simp only [LinearMap.comp_apply,Universal.tensor_action,visit_product,map_add,
    V.intertwine,Module.End.one_apply]

theorem reproduce {G : Operator X} (s : SymmetricOp G) {m : ℕ} [NeZero m]
    {M : ZMod m → Operator X} (f : Reservoir.implements G r M) :
    Reservoir.implements G q M := by
  obtain ⟨T,p,c,k⟩ := f
  refine ⟨_,induced T _ V.together p,fun j => pulled_commutes _ _ _ _
    (joined_sym _ _ s q.herm) (joined_sym _ _ s r.herm) (V.preserve G) (c j),?_⟩
  intro j u
  rw [mean,pull_form,visit_product,Module.End.one_apply,V.state]
  exact k j u
end Copy

end ClockNetwork.Compressed
