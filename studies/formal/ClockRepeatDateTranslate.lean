import Formal.ClockRepeatDateIdentity

/-!
The cubic identity reproduces the input vector by convolution with the square. Use a coherent sum of permuted test kets to transfer this constraint to the output.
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

def probe (d : Equiv.Perm I → ℂ) (r : (I → X) → ℂ) :=
  (∑ p, d p • permute p⁻¹ r) + (32:ℂ) • r

omit [Fintype X] in
theorem distribute (d : Equiv.Perm I → ℂ) (r : (I → X) → ℂ) (p : Equiv.Perm I) :
    permute p (probe d r) =
    (∑ q, d q • permute (q⁻¹*p) r) + (32:ℂ) • permute p r := by
  funext k
  simp only [probe,permute,Pi.add_apply,Finset.sum_apply,Pi.smul_apply]
  rfl

theorem pairing (a : Rule h d) (r s u v : (I → X) → ℂ) (k : Equiv.Perm I) :
    transform (probe d r) (probe d s) u v k =
    conv d (transform r s u v) k + 32*transform r s u v k := by
  simp only [transform,distribute,LateSign.dot_plus,dot_sum_left,dot_scale_l,
    map_ofNat,a.even,conv,mul_sub,sum_sub_distrib]
  ring

theorem relation (a : Rule h d) (b : Pattern F G h c) (o : Observable R) :
    conv d (output F G R) 1 = -32*output F G R 1 := by
  have n (k : Equiv.Perm I) :
      conv d (input F G) k = (2*Complex.I*(c:ℂ)) * conv d h k := by
    rw [conv,conv,mul_sum]
    exact sum_congr rfl fun p _ => by rw [b];ring
  have y := SparseCycle.vanish (r:=probe d (tensor F)) (s:=probe d (tensor G))
    (u:=tensor F) (v:=tensor G) o (fun k => by
      rw [pairing a,← PortAverage.input,n,b,a.cube]
      ring)
  rw [pairing a,← PortAverage.output] at y
  exact (eq_neg_of_add_eq_zero_left y).trans (by ring)

end ClockNetwork.RepeatDate
