import Formal.ClockTwinMinimumCost

/-!
Every joint effect produces a continuous response of the allowed kind. Independent probabilities for a finite lottery can be absorbed into the response on each branch.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.TwinMinimum
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection
open BinarySign (op mat)
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open UnitaryClock (Model)
open ShellSign (Allowed)
open scoped Matrix ComplexOrder MatrixOrder Kronecker ComplexConjugate Matrix.Norms.Frobenius
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
variable {U : Mat X} {V : Mat Y} {C : Model U} {B : Model V}
variable {x : X → ℂ} {y : Y → ℂ}
variable {d : I → ℝ} {l : J → ℝ} {t s a b : ℝ}

def measured (T : Register.Operator ((I → X × X) × (J → Y × Y)))
    (w : ℝ) : Response X Y I J :=
  fun z => w * probability T (RayFrame.joint z.1 ⊗ₖ RayFrame.joint z.2)

theorem continuous_joint (X I : Type) [Fintype I] :
    Continuous (RayFrame.joint (X:=X) (Y:=I)) := by
  refine continuous_matrix fun x y => ?_
  exact continuous_finset_prod _ fun i _ => (continuous_apply i).matrix_elem (x i) (y i)

theorem measured_continuous (T : Register.Operator ((I → X × X) × (J → Y × Y))) (w : ℝ) :
    Continuous (measured T w) := by
  have u := (continuous_joint (X × X) I).comp (continuous_fst (Y:=Inputs Y J))
  have v := (continuous_joint (Y × Y) J).comp (continuous_snd (X:=Inputs X I))
  exact continuous_const.mul (Complex.continuous_re.comp
    (((continuous_const (y:=mat T)).mul (UnitaryAverage.kron u v)).matrix_trace))

def branch (d : I → ℝ) (l : J → ℝ)
    (T : Register.Operator ((I → X × X) × (J → Y × Y))) (w : ℝ) : Query X Y where
  Left := I
  Right := J
  leftFinite := inferInstance
  rightFinite := inferInstance
  left := d
  right := l
  f := measured T w
  continuous := measured_continuous T w

def data (C : Model U) (x : X → ℂ) (d : I → ℝ) (t : ℝ) (W : Mat (X × X)) :=
  RayFrame.joint (ShellSign.inputs C x d t W)

theorem single (C : Model U) (x : X → ℂ) (d : I → ℝ)
    (B : Model V) (y : Y → ℂ) (l : J → ℝ)
    (T : Register.Operator ((I → X × X) × (J → Y × Y))) (t s : ℝ)
    (W : Mat (X × X)) (R : Mat (Y × Y)) :
    rate (fun _ : Unit => branch d l T 1) C x B y t s W R =
      ParityRead.score T (data C x d t W) (data C x (-d) t W)
        (data B y l s R) (data B y (-l) s R) := by
  simp only [rate,Query.payoff,branch,contrast,measured,one_mul,Fintype.sum_unique,
    ParityRead.score,data]
  ring

end ClockNetwork.TwinMinimum
