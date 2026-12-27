import Formal.ClockOddProbeCatalogue
import Formal.ClockTrialsConfidence
import Formal.ClockPhaseAccuracyBounds

/-!
The binary schedule is classical once the two conserved meters are fixed. A mirror pair, even a single symmetric preparation, defeats every adaptive rule on these data.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddTrial
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open Filter Topology
open scoped Matrix ComplexConjugate
open UnitaryClock (Model)
variable {X : Type} [Fintype X] {U : Mat X} {C : Model U} {x : X → ℂ}
variable {A B J : Type} {data : A × Bool → ClockTrials.Table J} {q : B → J × ℝ} {f : A → X → ℂ}
variable {t δ : ℝ}
local instance (priority := 2000) : DecidableEq (Fin 3) := fun a b => Classical.propDecidable (a=b)

def response (C : Model U) (f : A → X → ℂ) (z : A × Bool) : ClockTrials.Table Bool :=
  fun b t => OddProbe.target (OddProbe.value C (f z.1) (if z.2 then t else -t)) b

def NoFlip (C : Model U) (f : A → X → ℂ) :=
  ∀ i j, ¬OddFlip.Opposite C (f i) (f j)

theorem valid (C : Model U) (e : Normal f) (z : A × Bool) :
    ClockTrials.Valid (response C f z) := by
  intro b t
  have w := ShellSign.phase_allowed (UnitaryClock.total C) (UnitaryClock.localLaw C) 0
  rw [response,← OddProbe.rates C (e z.1) b _ 0 w.1]
  exact PhaseAccuracy.valid (ShellSign.state C (e z.1) _ _ w).1 (OddProbe.available _ b).1

theorem mirror (h : OddFlip.Opposite C (f i) (f j)) :
    response C f (i,true) = response C f (j,false) := by
  funext b t
  simp only [response,if_true,Bool.false_eq_true,if_false,OddProbe.obstruction h]

theorem necessary (e : Normal f) (h : ClockTrials.Better (response C f) Prod.snd) :
    NoFlip C f := by
  obtain ⟨D,d⟩ := h
  intro i j w
  have p := d (i,true)
  rw [mirror w] at p
  exact (by decide : true ≠ false) (ClockTrials.unique (valid C e _) p (d (j,false)))

end ClockNetwork.OddTrial
