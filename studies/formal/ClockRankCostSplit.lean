import Formal.ClockRankCostCommutant

/-!
Split the original Hamiltonian into two commuting operators.
One is compatible with the question. All levels of the other
lie in the rational span of the visible differences.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.RankCost
open Readout Resonance Register Offset Apparatus Grouped

open Storage
variable {X : Type} [Fintype X] {H P : Operator X}

open Reservoir

theorem split (s : SymmetricOp H) (P : Operator X) :
    ∃ (F K : Operator X) (I : Type) (_ : Fintype I) (E : I → ℝ),
      H = F + K ∧ SymmetricOp F ∧ SymmetricOp K ∧ Commute F K ∧ Commute F P ∧
      Nonempty (Bands K E) ∧ ∀ i, E i ∈ space H P := by
  let A := energyBasis s
  let I := Set.range A.energy
  let E : I → ℝ := Subtype.val
  let B : Bands H E := fromLevels s Subtype.val_injective (Storage.cover A)
  obtain ⟨π,w,v⟩ := projection H P
  let K := diagonal B π
  let J := Set.range (π ∘ E)
  refine ⟨H-K,K,J,_,Subtype.val,(sub_add_cancel H K).symm,remainder_sym B s π,
    herm B π,(stays B s π).sub_left (Commute.refl _),remainder B s v,
    ⟨fromLevels (herm B π) Subtype.val_injective (spectrum B s π)⟩,?_⟩
  rintro ⟨_,i,rfl⟩
  exact w (E i)

end ClockNetwork.RankCost
