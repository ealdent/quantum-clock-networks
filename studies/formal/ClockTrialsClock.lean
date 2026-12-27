import Formal.ClockTrialsStationary

/-!
All finite menus of normalized free-energy eigenstates
and free-commuting binary effects for the clock banks fit
the same test with at most 745 distinct offsets.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ClockTrials
open Readout Resonance Register Offset Apparatus Grouped

open Stationary
variable {X J : Type} [Fintype X] [Fintype J] {d : ℕ} [NeZero d]
variable (φ ψ : Source d) {G : Operator X} {δ : ℝ} (Q : Pair G δ)
variable (s : SymmetricOp G) (h : weight φ = 1) (k : weight ψ = 1)

local notation "S" => Space d (Bank d X)
local notation "F" => free G d
local notation "B" => Stationary.bands φ ψ Q h k

include s
theorem clock (a : ℝ) (u : J → S → ℂ) (M : J → Operator S) (e : J → ℝ)
    (m : ∀ j, Effect (M j)) (g : ∀ j, Commute F (M j))
    (v : ∀ j, weight (u j) = 1) (y : ∀ j, Eigen F (e j) (u j))
    {W : ℝ} (w : 0 < W) :
    Experiment B a (Register.total d δ) u M e F (Onset.beats a) 745 W := by
  have z := Offset.conserves Q s d
  exact stationary B a _ u M e (lift_sym _ z.herm) (Offset.symmetric _ _ _ _)
    (Offset.commutes _ _ _ z φ ψ).symm m g v y (Onset.contains (FiniteDial.all_gaps a))
    (Onset.clock_count a) w

end ClockNetwork.ClockTrials
