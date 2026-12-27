import Formal.ClockLampCutBias

/-!
For a fixed cut no randomized use of the four records can beat
the better parity. The sum of absolute row differences reduces
to twice the earlier bias in absolute value.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampCut
open Readout Resonance Register Offset Apparatus Grouped

open LampOrder LampOrbit LampLimit LampDecision FiniteDial Spectrum Storage Onset
variable {A Y : Type} [Fintype A] [Fintype Y] {a d z δ : ℝ}
variable {R : Rule levels a A} {D : Rule levels a (A ⊕ Y)}
open Stationary Reservoir
variable {X : Type} [Fintype X] {F K P : Operator X} {b : ℝ}
variable (B : Bands K levels) (W : HiddenBit.Twins F K P b)

variable (s : SymmetricOp K)
include s
theorem pooled_value (R : Rule levels a A) (θ : ℝ) :
    LampDecision.value (merge (side R θ) (delta B W R)) = 1/2+|bias B W R θ| := by
  let y := merge (side R θ) (delta B W R)
  have h : y true = bias B W R θ := by
    unfold y merge bias
    refine sum_congr ?_ (fun _ _ => rfl)
    ext i
    simp [side]
  have j : ∑ i, y i = 0 := by
    rw [← blind B W s R,← sum_fiberwise univ (side R θ) (delta B W R)]
    unfold y merge
    refine sum_congr rfl fun k _ => ?_
    refine sum_congr ?_ (fun _ _ => rfl)
    ext i
    simp
  rw [Fintype.sum_bool,h] at j
  have k : y false = -bias B W R θ := by linarith only [j]
  change 1/2+(∑ i, |y i|)/2 = _
  rw [Fintype.sum_bool,h,k,abs_neg]
  ring

theorem best_cut (p : Sharp P) (R : Rule levels a A) (θ : ℝ)
    {T : Bool × ZMod 2 → Operator (X × Fin 28)} (q : Delivers R B F P b θ T) :
    IsGreatest (achieved T (mark B W.u) (mark B W.v))
      (max (accuracy B W R true θ) (accuracy B W R false θ)) := by
  have l : achieved T (mark B W.u) (mark B W.v) =
      scores (pool (side R θ) (R.table b B P W.u)) (pool (side R θ) (R.table b B P W.v)) := by
    rw [← q.2.2 _ _ W.first,← q.2.2 _ _ W.second]
    rfl
  rw [l,direct B W s p,LampCut.reverse B W s p,sub_eq_add_neg,← add_max,← abs_eq_max_neg,
    ← pooled_value B W s]
  exact grouped _ R.total (R.row b B s p W.one) (R.row b B s p W.two)

end ClockNetwork.LampCut
