import Formal.ClockStationaryIsometry

/-!
Conservation on the encoded experiment is equivalent to conservation
on the original space when the encoding intertwines their two laws.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Stationary
open Readout Resonance Register Offset Apparatus Grouped

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z]
variable {H P : Operator X}

variable (V : Offset.Map X Y) {J : Operator Y}
variable (s : SymmetricOp H) (t : SymmetricOp J) (w : ∀ u, V (H u) = J (V u))
include s t w

theorem adjoint_energy (v : Y → ℂ) : back V (J v) = H (back V v) := by
  apply Apparatus.equal
  intro u
  rw [Offset.pairing,s,Offset.pairing,w,t]

theorem lifted_commutes {M : Operator X} (c : Commute H M) : Commute J (lift V M) := by
  apply LinearMap.ext
  intro u
  rw [Module.End.mul_apply,Module.End.mul_apply,lift,LinearMap.comp_apply,LinearMap.comp_apply,
    LinearMap.comp_apply,LinearMap.comp_apply,← w,adjoint_energy V s t w,commute_apply _ _ c]

theorem realizes_iff {M : Operator X} (m : Effect M) (h : ∀ u, weight (V u) = weight u) :
    (∃ T, Effect T ∧ Commute J T ∧ ∀ u, mean T (V u) = mean M u) ↔ Commute H M := by
  constructor
  · rintro ⟨T,b,c,e⟩
    have q : pullback V T = M := by
      apply by_mean (pulled_effect V T h b).herm m.herm
      intro u
      rw [mean,pull_form]
      exact e u
    rw [← q]
    exact pulled_commutes V T H J s t w c
  intro c
  exact ⟨lift V M,lifted_effect V h m,lifted_commutes V s t w c,lifted_answer V h M⟩

end ClockNetwork.Stationary
