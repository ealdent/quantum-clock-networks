import Formal.ClockRankCostOrder

/-!
Rank zero is exactly commutation, regardless of degeneracy.
The empty set of visible gaps, for example for the zero projector,
has the same treatment as a set containing only zero.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.RankCost
open Readout Resonance Register Offset Apparatus Grouped

open Storage
variable {X : Type} [Fintype X] {H P : Operator X}

open Selection
theorem empty_span (s : SymmetricOp H) :
    rank H P = 0 ↔ ∀ L : Link H P, L.gap = 0 := by
  letI : Module.Finite ℚ (space H P) := Module.Finite.span_of_finite ℚ (finite s P)
  rw [rank,Submodule.finrank_eq_zero,space,Submodule.span_eq_bot]
  constructor
  · exact fun h L => h L.gap (Set.mem_range_self L)
  rintro h _ ⟨L,rfl⟩
  exact h L

theorem commuting (s : SymmetricOp H) : rank H P = 0 ↔ Commute H P := by
  rw [empty_span s]
  constructor
  · intro a
    let R := Reservoir.energyBasis s
    let B : Bands H (fun i : Set.range R.energy => i.val) :=
      fromLevels s Subtype.val_injective (Storage.cover R)
    exact across B s id B.value (fun L => sub_eq_zero.mp (a L))
  intro h L
  have u := s L.u (P L.v)
  rw [commute_apply _ _ h,L.second,L.first,map_smul,dot_scale_l,dot_scale_r,
    Complex.conj_ofReal] at u
  have e := mul_right_cancel₀ L.visible u
  exact sub_eq_zero.mpr (Complex.ofReal_injective e.symm)

theorem impossible (s : SymmetricOp H) (b : Sharp P) (d : 0 < rank H P) :
    sizes H P 0 = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro n ⟨Y,f,r,_,q⟩
  exact d.ne' ((empty_span s).mpr (fun L => by_contra fun w => exact_obstruction s b L w q))

end ClockNetwork.RankCost
