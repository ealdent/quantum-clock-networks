import Formal.ClockLotFrameFixed

/-!
A finite independent draw specifies a label pattern and one joint effect. The common unknown population, spacing, origin and frame are the same for all possible tickets. Charge the largest ticket width.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LotFrame
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open BinarySign (op mat)
open UnitaryAverage (BasisChange Actions Fixed mixes)
open CycleProbe (changeBasis)
open ShellSign (Allowed)
open OddFlip (clock qubit)
open PortPoly (Lab Wins)
open BlindFrame (repeatOn)
open BlindStep (Pattern width)
open UnitaryClock (total)
open scoped Matrix ComplexConjugate Real Matrix.Norms.Frobenius
variable {I J : Type} [Fintype I] [Fintype J] {L : J → Pattern}
variable {U V W : Mat Lab} {p t a : ℝ} {d : I → ℝ}
variable {A B : Bank L}

structure Ticket where
  plan : Pattern
  reader : Operator (plan.Ports → Lab)
  legal : Effect reader

structure Game where
  Index : Type
  finite : Fintype Index
  trial : Index → Ticket
  prob : Index → ℝ
  nonnegative : ∀ j, 0 ≤ prob j
  total : ∑ j, prob j = 1

attribute [instance] Game.finite

def Ticket.yes (b : Ticket) (p t a : ℝ) (W : Mat Lab) (s : Bool) :=
  let d := BlindStep.date b.plan.label t
  RayFrame.read b.reader (ShellSign.inputs clock (qubit p) (if s then d else -d) a W)

def Game.pattern (G : Game) (i : G.Index) := (G.trial i).plan
def Game.bank (G : Game) : Bank G.pattern := fun i => mat (G.trial i).reader
def Game.cap (G : Game) (n : ℕ) := ∀ i, width (G.pattern i) ≤ n
def Game.fits (G : Game) := ∀ i, Fits (G.trial i).reader
def Game.yes (G : Game) (p t a : ℝ) (W : Mat Lab) (s : Bool) :=
  ∑ i, G.prob i * (G.trial i).yes p t a W s

def WinsAt (G : Game) (p t : ℝ) :=
  ∀ a W, Allowed (total clock) W → G.yes p t a W false < G.yes p t a W true

def Reads (S T : Set ℝ) (n : ℕ) :=
  ∃ G : Game, G.cap n ∧ ∀ p ∈ S, ∀ t ∈ T, WinsAt G p t

def Physical (S T : Set ℝ) (n : ℕ) :=
  ∃ G : Game, G.cap n ∧ G.fits ∧ ∀ p ∈ S, ∀ t ∈ T, ∀ a W, Allowed (total clock) W →
    G.yes p t a W false < 1/2 ∧ 1/2 < G.yes p t a W true

theorem mean (G : Game) (p t a : ℝ) (W : Mat Lab) :
    (G.yes p t a W true + 1 - G.yes p t a W false)/2 =
      ∑ i, G.prob i * ShellSign.outcome clock (qubit p)
        (BlindStep.date (G.trial i).plan.label t) (-BlindStep.date (G.trial i).plan.label t)
        (G.trial i).reader a W := by
  conv_lhs => lhs;lhs;rhs;rw [← G.total]
  rw [Game.yes,Game.yes,← sum_add_distrib,← sum_sub_distrib,Finset.sum_div]
  refine sum_congr rfl (fun i _ => ?_)
  simp only [Ticket.yes,ShellSign.outcome,if_true,Bool.false_eq_true,if_false]
  ring

theorem forget {S T : Set ℝ} {n : ℕ} (r : Physical S T n) : Reads S T n := by
  obtain ⟨G,k,_,g⟩ := r
  exact ⟨G,k,fun p h t b a W w => (g p h t b a W w).1.trans (g p h t b a W w).2⟩

end ClockNetwork.LotFrame
