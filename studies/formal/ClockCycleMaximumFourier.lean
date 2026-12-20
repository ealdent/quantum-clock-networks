import Formal.ClockCycleMaximumReduce

/-!
Decompose the polynomial in the three-cycle into three scalar responses. Only the terms from transpositions remain to be controlled.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.CycleMaximum
open Readout Resonance Offset Apparatus Grouped

open Register (Operator)
open EnergyShell BinaryStates Selection Witness
open BinarySign (op mat)
open scoped ComplexConjugate ComplexOrder MatrixOrder Kronecker
variable {Z : Type} [Fintype Z] {A B C U : Mat Z} {F : Z → ℝ} {a : ℂ}
open CycleProbe (Three turn cycle copies changeBasis)
open UnitaryAverage (BasisChange Actions Fixed relabel)
variable {D R : Mat (Three Z)} {x y : Three Z} {i j k l : Z}
open CycleProbe (omega)
open CycleProbe renaming Root → IsRoot3, sector → channel3
open ThreeSymmetry (Invariant group parallel first last outer form)
open UnitaryAverage (mixes)
variable {V M L : Mat Z} {G : Set (Mat Z)} {T : Operator Z}
variable {b c u v w : ℂ}

def radial (Z : Type) [Fintype Z] (a b c : ℂ) :=
  a • (1 : Mat (Three Z)) + b • cycle Z + c • (cycle Z * cycle Z)

def response (a b c z : ℂ) := a + b * conj z + c * z

theorem combine : conj omega = -1 - omega := by
  apply Complex.ext <;>
    simp [CycleProbe.omega]
  ring

theorem complete (Z : Type) [Fintype Z] :
    channel3 Z 1 + channel3 Z omega + channel3 Z (conj omega) = 1 := by
  simp only [channel3,map_one,starRingEnd_self_apply]
  rw [combine]
  module

theorem acts {z : ℂ} (h : IsRoot3 z) (Z : Type) [Fintype Z] (a b c : ℂ) :
    radial Z a b c * channel3 Z z = response a b c z • channel3 Z z := by
  rw [radial,add_mul,add_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.smul_mul,one_mul,
    mul_assoc,CycleProbe.eigen Z h,Matrix.mul_smul,CycleProbe.eigen Z h,
    smul_smul (conj z),h.2,response]
  module

theorem polynomial (Z : Type) [Fintype Z] (a b c : ℂ) :
    radial Z a b c = response a b c 1 • channel3 Z 1 +
      response a b c omega • channel3 Z omega +
      response a b c (conj omega) • channel3 Z (conj omega) := by
  calc
    _ = radial Z a b c * (channel3 Z 1 + channel3 Z omega + channel3 Z (conj omega)) := by
      rw [complete,mul_one]
    _ = _ := by
      rw [mul_add,mul_add,acts CycleProbe.plain,acts CycleProbe.primitive,
        acts CycleProbe.other]

theorem right {z : ℂ} (h : IsRoot3 z) (Z : Type) [Fintype Z] :
    channel3 Z z * cycle Z = conj z • channel3 Z z := by
  rw [← CycleProbe.eigen Z h]
  simp only [channel3,Matrix.smul_mul,Matrix.mul_smul,mul_add,add_mul,mul_one,one_mul,
    mul_assoc]

end ClockNetwork.CycleMaximum
