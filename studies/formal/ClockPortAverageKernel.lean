import Formal.ClockPortAveragePermutations

/-!
An invariant matrix commutes with the full permutation average of any outer product, including coherent superpositions of inputs.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PortAverage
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

theorem expansion (r s : (I → X) → ℂ) :
    kernel r s = ∑ x, ∑ y, (r x * conj (s y)) •
      kernel (LateSign.ket x) (LateSign.ket y) := by
  simp only [kernel,Finset.smul_sum]
  conv_rhs =>
    arg 2;ext x;rw [sum_comm]
  symm
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  ext i j
  simp [Matrix.sum_apply,Matrix.vecMulVec_apply,Pi.star_apply,permute,LateSign.ket]

theorem commutes (h : Fixed (group X I) R) (r s : (I → X) → ℂ) :
    Commute (kernel r s) R := by
  rw [expansion]
  change _ * _ = _ * _
  rw [sum_mul,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_mul,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have q := pure h (fun k => LateSign.ket (i k)) (fun k => LateSign.ket (j k))
  rw [column,column] at q
  exact (q.smul_left _).eq

theorem pairing (r s u v : (I → X) → ℂ) :
    dot u (kernel r s *ᵥ v) =
      ∑ p : Equiv.Perm I, dot u (permute p r) * dot (permute p s) v := by
  rw [kernel,Matrix.sum_mulVec,dot_sum_r]
  refine sum_congr rfl fun p _ => ?_
  have e : Matrix.vecMulVec (permute p r) (star (permute p s)) *ᵥ v =
      dot (permute p s) v • permute p r := by
    rw [Matrix.vecMulVec_mulVec]
    ext i
    exact mul_comm _ _
  rw [e,dot_scale_r,mul_comm]

theorem transfer (h : Fixed (group X I) R) (a : R.IsHermitian) (r s u v : (I → X) → ℂ) :
    dot (R *ᵥ u) (kernel r s *ᵥ v) = dot u (kernel r s *ᵥ (R *ᵥ v)) := by
  rw [Matrix.mulVec_mulVec,(commutes h r s).eq,← Matrix.mulVec_mulVec]
  exact (BinarySign.symmetric a u _).symm

end ClockNetwork.PortAverage
