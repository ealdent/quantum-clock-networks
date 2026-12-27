import Formal.ClockRepeatDateAdverse

/-!
Represent convolution by linear combinations of tensor permutations. The signed sum is skew-Hermitian, satisfies a cubic, and commutes with the sum of any common one-port energy.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.RepeatDate
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open BinarySign (op mat)
open UnitaryAverage (BasisChange Fixed Actions)
open CycleProbe (changeBasis)
open scoped ComplexConjugate Matrix
variable {X I : Type} [Fintype X] [Fintype I]
variable {U V A B : Mat X} {x y : X → ℂ} {F G : I → X → ℂ}
local instance (priority := 2000) (I X : Type) : DecidableEq (I → X) :=
  fun i j => Classical.propDecidable (i=j)
variable {R : Mat (I → X)} {i j : I}
variable {T : Operator (I → X)}
variable {r s u v : (I → X) → ℂ} {p q : Equiv.Perm I}
open PortAverage
variable {c : ℝ} {h d : Equiv.Perm I → ℂ}

def action (X : Type) (h : Equiv.Perm I → ℂ) := ∑ p, h p • shuffle X p

theorem compose (X : Type) [Fintype X] (p q : Equiv.Perm I) :
    shuffle X p * shuffle X q = shuffle X (p*q) := by
  ext x y
  rw [RayFrame.shuffle,UnitaryAverage.row]
  rfl

theorem inverse (X : Type) [Fintype X] (p : Equiv.Perm I) :
    (shuffle X p)ᴴ = shuffle X p⁻¹ := by
  have a : (shuffle X p)ᴴ * shuffle X p = 1 := moves X p
  have b : shuffle X p * shuffle X p⁻¹ = 1 := by
    rw [compose,mul_inv_cancel]
    ext x y
    rw [RayFrame.shuffle,UnitaryAverage.relabel,Matrix.one_apply]
    rfl
  exact left_inv_eq_right_inv a b

theorem multiply (X : Type) [Fintype X] (h d : Equiv.Perm I → ℂ) :
    action X h * action X d = action X (conv h d) := by
  rw [action,action,action,sum_mul]
  simp only [conv,sum_smul,mul_sum,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,compose]
  rw [sum_comm (f:=fun q p => (h p * d (p⁻¹*q)) • shuffle X q)]
  refine sum_congr rfl fun p _ => ?_
  refine Fintype.sum_equiv (Equiv.mulLeft p) _ _ fun q => ?_
  simp only [Equiv.coe_mulLeft,inv_mul_cancel_left]
  rw [mul_comm (d q)]

theorem skew (a : Rule h d) (X : Type) [Fintype X] :
    (action X h)ᴴ = -action X h := by
  rw [action,Matrix.conjTranspose_sum,← sum_neg_distrib]
  refine Fintype.sum_equiv (reverse I) _ _ fun p => ?_
  change _ = -(h p⁻¹ • shuffle X p⁻¹)
  rw [Matrix.conjTranspose_smul,Complex.star_def,a.real,inverse,a.odd,neg_smul,neg_neg]

theorem cubic (a : Rule h d) (X : Type) [Fintype X] :
    action X h * action X h * action X h = (-32:ℂ) • action X h := by
  rw [multiply,a.square,multiply,action,action,smul_sum]
  exact sum_congr rfl fun p _ => by rw [a.cube,smul_smul]

theorem conserved (h : Equiv.Perm I → ℂ) (A : X → ℝ) :
    Commute (Epoch.law (energy I A)) (action X h) :=
  Commute.sum_right _ _ _ fun p _ =>
    (Epoch.diagonal_law (RayFrame.fixed A p)).smul_right _

end ClockNetwork.RepeatDate
