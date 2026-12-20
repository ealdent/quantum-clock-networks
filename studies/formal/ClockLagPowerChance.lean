import Formal.ClockLotListProfile

/-!
Born normalization on every ticket, before and after a random draw of the layout.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LagPower
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open ShellSign (Allowed)
open OddFlip (clock qubit)
open PortPoly (Lab Witness skew overlap)
open PortRead (gain)
open PortCut (Ordered changes candidates)
open LotFrame (Game Ticket Bank)
open LagMoment (Terms Scheme)
open UnitaryClock (total)
open scoped Matrix ComplexConjugate Real Matrix.Norms.Frobenius
variable {I J : Type} [Fintype I] [Fintype J] {L : J → BlindStep.Pattern}
variable {G : Game} {W : Mat Lab} {R : Bank G.pattern}
variable {i j a e m n k N : ℕ} {p t x y u b δ τ : ℝ}
variable {S T : Set ℝ} {l : List ℝ} {f g : ℝ → ℝ → ℝ}

local instance (priority := 2100) : DecidableEq Lab := fun x y => Classical.propDecidable (x=y)
local instance (priority := 2600) : DecidableEq (I → Lab) := fun x y => Classical.propDecidable (x=y)

def score (G : Game) (p t z : ℝ) (W : Mat Lab) :=
  (G.yes p t z W true + 1 - G.yes p t z W false)/2

theorem ticket (q : Ticket) (s : Bool) (h : p ∈ Set.Icc (0:ℝ) 1)
    (v : Allowed (total clock) W) (t z : ℝ) :
    q.yes p t z W s ∈ Set.Icc (0:ℝ) 1 := by
  simp only [LotFrame.Ticket.yes,RayFrame.read,ShellSign.underlying,RayFrame.combine,prob_ray]
  refine ⟨q.legal.lower _,(q.legal.upper _).trans ?_⟩
  apply le_of_eq
  exact tensor_weight (still (ShellSign.normal (UnitaryClock.encoded clock)
    (ShellSign.prepared clock (OddFlip.ready h.1 h.2) _))
    (UnitaryAverage.compose v.1 (UnitaryClock.shift _ _)))

theorem chance (G : Game) (s : Bool) (h : p ∈ Set.Icc (0:ℝ) 1)
    (v : Allowed (total clock) W) (t z : ℝ) :
    G.yes p t z W s ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · exact sum_nonneg fun i _ => mul_nonneg (G.nonnegative i) (ticket _ s h v t z).1
  rw [← G.total]
  exact sum_le_sum fun i _ => mul_le_of_le_one_right (G.nonnegative i) (ticket _ s h v t z).2

theorem bounds (G : Game) (h : p ∈ Set.Icc (0:ℝ) 1) (v : Allowed (total clock) W) (t z : ℝ) :
    score G p t z W ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨a,b⟩ := chance G true h v t z
  obtain ⟨c,d⟩ := chance G false h v t z
  unfold score
  constructor <;> linarith

end ClockNetwork.LagPower
