import Formal.ClockLampTrialsConcentration
import Formal.ClockLampTrialsMajority

/-!
A concrete nonadaptive experiment. Each pair asks for
one observation in each column at the same delay and
updates the count by its signed difference.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampTrials
open Readout Resonance Register Offset Apparatus Grouped

open LampReturn LampMirror
variable {a h ε : ℝ} {α β : ℂ} {Y Z : Type}
open LampDirection
variable {x y : Bool → ℝ → ℝ} {P : LampMirror.Task Y}

def batch (s : ℝ) (F : ℝ → Trial Y) : ℕ → ℝ → Trial Y
  | 0,z => F z
  | n+1,z => .ask true s
    (.ask false s (batch s F n z) (batch s F n (z+1)))
    (.ask false s (batch s F n (z-1)) (batch s F n z))

theorem batch_cost (s : ℝ) {F : ℝ → Trial Y} {L : ℕ} (w : ∀ z, (F z).calls = L)
    (n : ℕ) (z : ℝ) : (batch s F n z).calls = L + 2*n := by
  induction n generalizing z with
  | zero => simp [batch,w]
  | succ n ih =>
    simp only [batch,Trial.calls,ih,max_self]
    omega

theorem expected (s : ℝ) (F : ℝ → Trial Y) (r : Y) (n : ℕ) (z : ℝ) :
    (batch s F n z).hit x r =
      average (x true s) (x false s) (fun y => (F y).hit x r) n z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => simp only [batch,Trial.hit,ih,average]

theorem sample (s : ℝ) (j : Valid x) {F : ℝ → Trial Y} {r : Y} {n : ℕ}
    (b : 0 < n) (e : 0 < ε) {c : ℝ} (d : c ≤ 1)
    (l : ∀ z : ℝ, |z/n - (x true s - x false s)| ≤ ε → c ≤ (F z).hit x r) :
    c - 2 * Real.exp (-(n:ℝ)*ε^2) ≤ (batch s F n 0).hit x r := by
  rw [expected]
  exact concentration (j true s) (j false s) e b d (fun z => ((F z).bounds j r).1) l

end ClockNetwork.LampTrials
