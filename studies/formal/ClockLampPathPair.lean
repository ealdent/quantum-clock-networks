import Formal.ClockLampPathReduce

/-!
Preserve the difference between the two scores and never
decrease the first. Then both improve or stay equal. The
full-label advantage dominates the change between cutoffs.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampPath
open Readout Resonance Register Offset Apparatus Grouped

open LampProfile LampCut LampOrbit LampLimit FiniteDial Spectrum Storage
variable {n : ℕ} {A : Type} [Fintype A] {a d z : ℝ}
open Stationary
variable {X : Type} [Fintype X] {F K P : Operator X} {b : ℝ}
variable (B : Bands K levels) (W : HiddenBit.Twins F K P b)
variable {u q : ℝ}

theorem control (R : Rule levels a A) (s : SymmetricOp K) (p : Sharp P) {θ τ : ℝ}
    (h : θ ≤ τ) : accuracy B W R true θ + accuracy B W R false τ ≤
      1/2 + LampCut.optimum B W R := by
  obtain ⟨g,m⟩ := locate R.time (sorted h)
  have x := jump (path (LampProfile.collect g (LampCut.delta B W R)))
  have t := (preserves g (LampCut.delta B W R)).trans (blind B W s R)
  rw [LampPath.recover t,graph B W R m] at x
  have k : LampCut.bias B W R θ - LampCut.bias B W R τ ≤ amount (LampCut.delta B W R) :=
    (le_abs_self _).trans (x.trans (decreases _ _))
  rw [LampProfile.score,direct B W s p,LampCut.reverse B W s p]
  linarith only [k]

theorem improve (R : Rule levels a A) {θ τ : ℝ} (v : Margin R θ z d) (w : Margin R τ z d) :
    ∃ (J : Type) (_ : Fintype J) (T : Rule levels a J),
      Fintype.card J ≤ 746 ∧ Function.Injective T.time ∧ Margin T θ z d ∧ Margin T τ z d ∧
      accuracy B W R true θ ≤ accuracy B W T true θ ∧
      accuracy B W T true θ - accuracy B W T false τ =
        accuracy B W R true θ - accuracy B W R false τ := by
  let x := reward B W a true θ
  let y := reward B W a false τ
  obtain ⟨J,i,T,r,b',l,g,u⟩ := LampPath.reduce R (fun t => x t-y t) x
  have e (s : ℝ) (m : Margin R s z d) : Margin T s z d := by
    refine ⟨m.1,fun j => ?_⟩
    obtain ⟨k,y⟩ := b' j
    rw [← y]
    exact m.2 k
  refine ⟨J,i,T,l,r,e θ v,e τ w,?_,?_⟩
  · rw [LampCut.average,LampCut.average]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right u (by norm_num))
  simp only [meanAt,x,y,mul_sub,sum_sub_distrib] at g
  simp only [LampCut.average]
  linarith only [g]

end ClockNetwork.LampPath
