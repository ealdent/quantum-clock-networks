import Formal.ClockOddPathRecord

/-!
The same two conserved tests give continuous binary response tables on physical trajectories, irrespective of the sign, origin or frame.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddPath
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open Filter Topology
open scoped Matrix ComplexConjugate
open UnitaryClock (Model)
variable {X : Type} [Fintype X] {U : Mat X} {C : Model U} {x : X → ℂ}
variable {A B J : Type} {data : A × Bool → ClockTrials.Table J} {q : B → J × ℝ} {f : A → X → ℂ}
variable {t δ : ℝ}
open OddTrial (limits Robust Uniform response)
open CycleProbe (changeBasis)
open ShellSign (Allowed)
open UnitaryClock (total source)
variable {W : Mat (X × X)} {u : ℝ} {I : Type} [Fintype I]

local instance (priority := 2000) : DecidableEq (Fin 3) := fun a b => Classical.propDecidable (a=b)

def table (v : Family X) : ClockTrials.Table Bool :=
  fun b t => observe (OddProbe.slots t) (OddProbe.meter (X × X) b) v

theorem settings : Continuous (table (X:=X)) :=
  continuous_pi fun _ => continuous_pi fun _ => physical _ _

theorem direct (e : Normal f) (i : A) (a : ℝ) (w : Allowed (total C) W) :
    table (path C (f i) a W) = response C f (i,true) := by
  funext b t
  exact OddProbe.rates C (e i) b t a w.1

theorem backward (e : Normal f) (i : A) (a : ℝ) (w : Allowed (total C) W) :
    table (reverse (path C (f i) a W)) = response C f (i,false) := by
  funext b t
  have h : -OddProbe.slots t = OddProbe.slots (-t) := by
    funext j
    fin_cases j <;> simp [OddProbe.slots]
  change OddMeter.rate C (f i) (-OddProbe.slots t) (OddProbe.meter (X × X) b) a W = _
  rw [h]
  exact OddProbe.rates C (e i) b (-t) a w.1

end ClockNetwork.OddPath
