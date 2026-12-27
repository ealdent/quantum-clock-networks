import Formal.ClockThreeSymmetrySupport

/-!
The phase argument extends commutation to every diagonal map, including projections. Injective relabelings preserve all matrix entries.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ThreeSymmetry
open Readout Resonance Offset Apparatus Grouped

open EnergyShell BinaryStates Selection Witness
open BinarySign (op mat)
open scoped ComplexConjugate ComplexOrder MatrixOrder Kronecker
variable {Z : Type} [Fintype Z] {A B C U : Mat Z} {F : Z → ℝ} {a : ℂ}
open CycleProbe (Three turn cycle copies changeBasis)
open UnitaryAverage (BasisChange Actions Fixed relabel)
variable {D R : Mat (Three Z)} {x y : Three Z} {i j k l : Z}

def map3 (f : Z → Z) := Prod.map (Prod.map f f) f

def weight3 (d : Z → ℂ) (x : Three Z) := d x.1.1 * d x.1.2 * d x.2

omit [Fintype Z] in
theorem preserve (d : Z → ℂ) (e : Related x y) : weight3 d x = weight3 d y := by
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [weight3,first,last,outer,turn] <;> ring

theorem diagonal (h : Invariant R) (d : Z → ℂ) :
    Commute (parallel (Matrix.diagonal d)) R := by
  change _ * _ = _ * _
  rw [parallel,copies,Matrix.diagonal_kronecker_diagonal,Matrix.diagonal_kronecker_diagonal]
  ext x y
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal]
  by_cases e : R x y = 0
  · rw [e,mul_zero,zero_mul]
  change weight3 d x * R x y = R x y * weight3 d y
  rw [preserve d (support h e),mul_comm]

omit [Fintype Z] in
theorem lifted (f : Z → Z) : relabel (map3 f) = parallel (relabel f) := by
  rw [map3,UnitaryAverage.together,UnitaryAverage.together];rfl

theorem relabeled (h : Invariant R) {f : Z → Z} (v : Function.Injective f) (x y : Three Z) :
    R (map3 f x) (map3 f y) = R x y := by
  apply UnitaryAverage.equivariant ((v.prodMap v).prodMap v)
  change Commute (relabel (map3 f)) R
  rw [lifted]
  exact means h (UnitaryAverage.permutation v)

theorem product (h : Commute (parallel A) R) (g : Commute (parallel B) R) :
    Commute (parallel (A*B)) R := by
  have t : parallel (A*B) = parallel A * parallel B := by
    simp only [parallel,copies,Matrix.mul_kronecker_mul]
  rw [t]
  exact h.mul_left g

end ClockNetwork.ThreeSymmetry
