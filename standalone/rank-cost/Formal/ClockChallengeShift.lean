import Formal.ClockChallengeAction

/-!
Work with an arbitrary conserved reader. The mean probability of
error on this pair controls every translated energy event.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Challenge
open Readout Resonance Register Offset Apparatus Storage

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z]
variable {H P : Operator X}

open Witness Selection
namespace Reader
variable [DecidableEq I] (D : Reader H Y) (B : Reservoir.Basis D.r.law I)
variable (s : SymmetricOp H) (b : Sharp P)
include s b

theorem change_bound (L : Link H P) (A : Set ℝ) :
    ‖dot L.u (P L.v)‖ *
      |(Storage.law D.r B).mass A L.x - (Storage.law D.r B).mass A L.y| ≤
    2 * Real.sqrt (weight L.u * weight L.v) * Real.sqrt (D.pair L) := by
  obtain ⟨p,q⟩ := mass L
  have left := D.cost_at B b L.v L.u p A L.y
  rw [← dual,Complex.norm_conj,mul_comm (weight L.v)] at left
  have right := D.cost_at B b L.u L.v q A L.x
  have e := (norm_sub_le _ _).trans (add_le_add left right)
  rw [Storage.identity B s b L.first L.second D.effect D.conserve,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,← mul_add] at e
  exact e.trans ((mul_le_mul_of_nonneg_left (D.combine b L) (Real.sqrt_nonneg _)).trans_eq
    (by ring))

theorem movement (L : Link H P) : (Storage.law D.r B).closeBy L.gap
    (L.factor * Real.sqrt (D.pair L)) := by
  intro A t
  have m := D.change_bound B s b L {w | w + (t-L.y) ∈ A}
  rw [← Law.shift,← Law.shift,show t-L.y+L.x=t+L.gap by unfold Link.gap;ring,
    sub_add_cancel] at m
  rw [Link.factor,div_mul_eq_mul_div,le_div_iff₀ (norm_pos_iff.mpr L.visible),mul_comm]
  exact m
end Reader

end ClockNetwork.Challenge
