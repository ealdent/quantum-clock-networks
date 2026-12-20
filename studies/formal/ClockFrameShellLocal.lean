import Formal.ClockFrameShellAll

/-!
In a stationary bipartite system, a shift on one side leaves both marginals fixed. For the matched encoding the physical left shift realizes the entire logical orbit.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FrameShell
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates Selection Witness
open BinarySign (op mat)
open CycleProbe (Three changeBasis)
open ExchangeRead (shifted)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate ComplexOrder MatrixOrder Kronecker
variable {X Y Z K : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype K]
variable {V : Matrix Y X ℂ} {W : Matrix K Z ℂ} {A B U : Mat X} {T : Operator Y}
variable {F H : X → ℝ} {s t : ℝ} {i j : X}

def keepLeft (M : Mat (X × Y)) : Mat X := fun i j => ∑ y, M (i,y) (j,y)
def keepRight (M : Mat (X × Y)) : Mat Y := fun i j => ∑ x, M (x,i) (x,j)

theorem marginals {M : Mat (X × Y)} {G : Y → ℝ}
    (p : ExchangeRead.Stationary (fun z => F z.1 + G z.2) M) (t : ℝ) :
    let N := shifted (fun z : X × Y => F z.1) M t
    keepLeft N = keepLeft M ∧ keepRight N = keepRight M := by
  constructor
  · ext i j
    apply sum_congr rfl
    intro y _
    by_cases h : M (i,y) (j,y) = 0
    · simp [ExchangeRead.entry,h]
    have e : F i = F j := add_right_cancel (p _ _ h)
    simp [ExchangeRead.entry,ExchangeRead.angle,e,ToneRead.spin,rotation]
  ext i j
  apply sum_congr rfl
  intro x _
  simp [ExchangeRead.entry,ExchangeRead.angle,ToneRead.spin,rotation]

def lab (F : X → ℝ) (A : Mat X) (t : ℝ) :=
  shifted (left F) (send (includeAt F) A) t

theorem translate (F : X → ℝ) (A : Mat X) (t : ℝ) :
    lab F A t = send (includeAt F) (shifted F A t) := by
  ext x y
  rw [lab,ExchangeRead.entry,entry,entry,ExchangeRead.entry]
  split
  · rfl
  rw [mul_zero]

theorem physical (p : Binary F) (g : State A) (t : ℝ) :
    State (lab F A t) ∧ ExchangeRead.Stationary (energy F) (lab F A t) ∧
    keepLeft (lab F A t) = keepLeft (send (includeAt F) A) ∧
    keepRight (lab F A t) = keepRight (send (includeAt F) A) := by
  refine ⟨?_,?_,marginals (F:=F) (G:=fun j : Fin 2 => (j.val:ℝ)) (confined (shell p) A) t⟩
  · rw [translate]
    exact state (encoded _) (FrameOrder.prepared g _ _)
  rw [translate]
  exact confined (shell p) _

end ClockNetwork.FrameShell
