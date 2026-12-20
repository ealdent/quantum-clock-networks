import Formal.ClockLampProfileClock

/-!
One energy-conserving measurement reports the time and lamp.
The stated profile is obtained from its actual joint probabilities.
Optimal guessing from the bins has exactly the specified advantage.
Unpooled records can retain a much larger advantage.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampProfile
open Readout Resonance Register Offset Apparatus Grouped

open LampOrder LampOrbit LampLimit LampCut FiniteDial Spectrum Storage
variable {I J A Y : Type} [Fintype I] [Fintype J] [Fintype A] [Fintype Y]
variable {a d z ε : ℝ} {n : ℕ}
open Stationary LampFrame
variable {X : Type} [Fintype X] {F K P : Operator X} {b : ℝ}
variable (B : Bands K levels) (W : HiddenBit.Twins F K P b)
variable (R : Rule levels a A)

open LampDecision

def observed (T : A × ZMod 2 → Operator X) (u : X → ℂ) : Results A :=
  fun i j => mean (T (i,j)) u

theorem readout [DecidableEq J] (g : A → J)
    (f : SymmetricOp F) (s : SymmetricOp K) (c : Commute F K) (p : Sharp P) :
    ∃ T, Reads R F B b (choice P) T ∧
      let x := observed T (mark B W.u)
      let y := observed T (mark B W.v)
      let v := collect g (LampCut.delta B W R)
      collect g (LampDecision.diff x y) = v ∧
      IsGreatest (scores (pool g x) (pool g y)) (1/2 + amount v) ∧
      IsGreatest (achieved T (mark B W.u) (mark B W.v)) (1/2+amount (LampCut.delta B W R)) := by
  obtain ⟨T,r,l,h⟩ := R.sample_joint b B f s c (binary p)
  have j : observed T (mark B W.u) = R.table b B P W.u :=
    funext fun i => funext fun k => h _ _ W.first i k
  have k : observed T (mark B W.v) = R.table b B P W.v :=
    funext fun i => funext fun k => h _ _ W.second i k
  refine ⟨T,⟨r,l,h⟩,?_⟩
  have t : collect g (LampCut.delta B W R) = merge g (LampCut.delta B W R) := by
    funext i
    unfold collect merge
    refine sum_congr ?_ (fun _ _ => rfl)
    ext a
    simp
  dsimp only
  rw [j,k,reports R B W h]
  refine ⟨rfl,?_,LampDecision.lamp R.total (R.row b B s p W.one) (R.row b B s p W.two)⟩
  rw [t]
  exact grouped _ R.total (R.row b B s p W.one) (R.row b B s p W.two)

end ClockNetwork.LampProfile
