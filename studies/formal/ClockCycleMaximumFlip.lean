import Formal.ClockCycleMaximumFourier

/-!
Every transposition reverses a cycle. Hence a sum of swaps has no diagonal block in a nonreal cycle sector.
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

def flips (Z : Type) (u v w : ℂ) : Mat (Three Z) :=
  u • relabel first + v • relabel last + w • relabel outer

theorem split (Z : Type) [Fintype Z] (a b c u v w : ℂ) :
    form Z a b c u v w = radial Z a b c + flips Z u v w := by
  simp only [ThreeSymmetry.form,radial,flips,add_assoc]

theorem reverses (Z : Type) [Fintype Z] (u v w : ℂ) :
    cycle Z * flips Z u v w * cycle Z = flips Z u v w := by
  have h (f : Three Z → Three Z) (p : ∀ x, turn (f (turn x)) = f x) :
      cycle Z * relabel f * cycle Z = relabel f := by
    ext x y
    rw [mul_assoc,ThreeSymmetry.turn_matrix,UnitaryAverage.row,UnitaryAverage.row]
    by_cases d : f x = y <;> simp [relabel,p,d]
  rw [flips,mul_add,mul_add,add_mul,add_mul]
  simp only [Matrix.mul_smul,Matrix.smul_mul,h first (fun _ => rfl),
    h last (fun _ => rfl),h outer (fun _ => rfl)]

theorem no_block {z : ℂ} (h : IsRoot3 z) (p : z ≠ 1) (Z : Type) [Fintype Z] (u v w : ℂ) :
    channel3 Z z * flips Z u v w * channel3 Z z = 0 := by
  let M := channel3 Z z * flips Z u v w * channel3 Z z
  have e : M = z • M := by
    dsimp only [M]
    conv_lhs => lhs;rhs;rw [← reverses Z u v w]
    rw [mul_assoc (cycle Z),← mul_assoc,← mul_assoc, right h,
      mul_assoc _ (flips Z u v w) (cycle Z),mul_assoc,mul_assoc (flips Z u v w),CycleProbe.eigen Z h]
    simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,h.2,mul_assoc]
  have m : (z-1) • M = 0 := by rw [sub_smul,one_smul,← e,sub_self]
  exact (smul_eq_zero.mp m).resolve_left (sub_ne_zero.mpr p)

theorem central (Z : Type) [Fintype Z] (u v w : ℂ) :
    channel3 Z 1 * flips Z u v w * channel3 Z 1 = flips Z u v w * channel3 Z 1 := by
  let N := flips Z u v w * channel3 Z 1
  have e : cycle Z * N = N := by
    dsimp only [N]
    conv_rhs => lhs;rw [← reverses Z u v w]
    rw [mul_assoc (cycle Z * _),CycleProbe.eigen Z CycleProbe.plain,map_one,one_smul,
      mul_assoc]
  change channel3 Z 1 * flips Z u v w * channel3 Z 1 = N
  rw [mul_assoc]
  change channel3 Z 1 * N = N
  rw [channel3,Matrix.smul_mul,add_mul,add_mul,one_mul,Matrix.smul_mul,Matrix.smul_mul,
    mul_assoc (cycle Z),e,e,map_one]
  module

end ClockNetwork.CycleMaximum
