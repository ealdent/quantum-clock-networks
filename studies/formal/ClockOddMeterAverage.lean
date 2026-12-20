import Formal.ClockOddBendCalendar
import Formal.ClockAbstainDevice
import Formal.ClockEpochSwap

/-!
Randomize equally between two binary effects. Both the energy law and Born probabilities are preserved by this operation.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddMeter
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open CycleProbe (Three copies changeBasis)
open UnitaryAverage (BasisChange)
open ShellSign (Allowed record)
open FrameShell (Iso)
open BinarySign (mat)
open scoped ComplexConjugate Matrix
open Filter Topology
local instance (priority := 2000) : DecidableEq (Fin 3) := fun a b => Classical.propDecidable (a=b)
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V : Mat X} {W : Mat Y} {E : Matrix Y X ℂ}
variable {f g : Fin 3 → X → ℂ} {d l : Fin 3 → ℝ}
variable {u v a b t s : ℝ} {m k : ℕ}
variable {M : Operator (Fin 3 → X)} {T : Operator (Three X)}
open UnitaryClock (Model embed)
variable {C : Model U} {x : X → ℂ}
open OddPower (three dates triangle scale)
open OddLag (First center)
open CycleProbe (omega)
open OddScore (link edge)
variable {Z : Type} [Fintype Z] {P Q : Operator Z} {ρ : Mat Z} {z : ℂ}

def average (P Q : Operator Z) := ((1/2 : ℝ):ℂ) • (P+Q)

theorem mean_eq (P Q : Operator Z) (u : Z → ℂ) :
    mean (average P Q) u = (mean P u + mean Q u)/2 := by
  simp only [average,mean,LinearMap.add_apply,LinearMap.smul_apply,dot_scale_r,dot_add_r,
    Complex.re_ofReal_mul,Complex.add_re]
  ring

theorem effect (p : Effect P) (q : Effect Q) : Effect (average P Q) := by
  constructor
  · intro u v
    simp only [average,LinearMap.smul_apply,LinearMap.add_apply,dot_scale_l,dot_scale_r,
      Complex.conj_ofReal,Universal.dot_plus,dot_add_r,p.herm u v,q.herm u v]
  · intro u
    rw [mean_eq]
    linarith [p.lower u,q.lower u]
  intro u
  rw [mean_eq]
  linarith [p.upper u,q.upper u]

theorem commutes {D : Mat Z} (p : Commute D (mat P)) (q : Commute D (mat Q)) :
    Commute D (mat (average P (1-Q))) := by
  simp only [average,BinarySign.mat,map_smul,map_add,map_sub,LinearMap.toMatrix'_one]
  exact (p.add_right ((Commute.one_right _).sub_right q)).smul_right _

theorem affine (P Q : Operator Z) (h : State ρ) :
    BinaryStates.probability (average P (1-Q)) ρ =
      (BinaryStates.probability P ρ + 1 - BinaryStates.probability Q ρ)/2 := by
  rw [add_sub_assoc,← Epoch.other h]
  simp only [average,BinaryStates.probability,map_smul,map_add,Matrix.smul_mul,add_mul,
    Matrix.trace_smul,Matrix.trace_add,smul_eq_mul,Complex.re_ofReal_mul,Complex.add_re]
  ring

end ClockNetwork.OddMeter
