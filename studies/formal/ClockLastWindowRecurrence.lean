import Formal.ClockLastWindowSplitter

/-!
Shift the vector relation by any number of dates, then take the overlap with the start. The resulting recurrence identifies every lag, well beyond the observation window.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LastWindow
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x y : X → ℂ}
variable {a b : ℝ} {z w : ℂ} {n m i j k t d : ℕ}
variable {f g : ℕ → X → ℂ} {c : ℕ → ℂ}
open SignWindow (lag)
open LateSign (triangle echo)

theorem Split.translate (s : Split f t a b z) (u : Orbit f) (j : ℕ) :
    f (t+(j+1)) = (a:ℂ) • f (j+1) + z • (f j - (a:ℂ) • f (t+j)) := by
  obtain ⟨V,_,h⟩ := SignWindow.move u (t+2) j
  have p (i : ℕ) (l : i < t+2) : V *ᵥ f i = f (j+i) := h ⟨i,l⟩
  have r := congrArg (fun y => V *ᵥ y) s.next
  dsimp only at r
  rw [Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,Matrix.mulVec_sub,
    Matrix.mulVec_smul,p _ (by omega),p 1 (by omega),p 0 (by omega),p t (by omega),
    add_zero,show j+(t+1) = t+(j+1) by omega,show j+t = t+j by omega] at r
  exact r

theorem Split.recurrence (s : Split f t a b z) (u : Orbit f) (j : ℕ) :
    lag f (t+(j+1)) = (a:ℂ) * lag f (j+1) + z * (lag f j - (a:ℂ) * lag f (t+j)) := by
  unfold SignWindow.lag
  rw [s.translate u,dot_add_r,dot_scale_r,dot_scale_r,dot_sub_r,dot_scale_r]

theorem Split.all_lags (s : Split f (n+1) a b z) (u : Orbit f) (i : ℕ) :
    lag f i = LateSign.echo n a b z i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rcases lt_trichotomy i (n+1) with r|rfl|r
    · rcases Nat.eq_zero_or_pos i with rfl|p
      · rw [LateSign.initial]
        exact u.normal 0
      rw [s.gap _ p r,LateSign.empty p (show i ≤ n by omega)]
    · exact s.echo.trans (LateSign.return_value ..).symm
    obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le (show n+2 ≤ i by omega)
    have w := LateSign.recurrence n j s.norm z
    dsimp only at w
    rw [show i = n+1+(j+1) by omega,s.recurrence u,w,
      ih (j+1) (by omega),ih j (by omega),ih (n+1+j) (by omega)]

end ClockNetwork.LastWindow
