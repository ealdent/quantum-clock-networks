import Formal.ClockPortAverageBound

/-!
Left-translation identities on the permutation products survive the contraction. This uses the same invariant observable for every test ket.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.SparseCycle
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
variable {B₀ : ℝ}


omit [Fintype X] [Fintype I] in
theorem add (p : Equiv.Perm I) (u v : (I → X) → ℂ) :
    permute p (u+v) = permute p u + permute p v := rfl

theorem shift (r s u v : (I → X) → ℂ) (p q : Equiv.Perm I) :
    transform (r+permute p r) (s+permute p s) u v q =
    transform r s u v q + transform r s u v (p*q) := by
  simp only [transform,add,compose,LateSign.dot_plus]
  ring

theorem shiftThree (r s u v : (I → X) → ℂ) (p q k : Equiv.Perm I) :
    transform (r+permute p r+permute q r) (s+permute p s+permute q s) u v k =
    transform r s u v k + transform r s u v (p*k) + transform r s u v (q*k) := by
  simp only [transform,add,compose,LateSign.dot_plus]
  ring

theorem vanish (o : Observable R) (h : ∀ k, transform r s u v k = 0) :
    transform r s (R *ᵥ u) (R *ᵥ v) 1 = 0 := by
  have b := contraction o r s u v
  have y := single_le_sum (s := univ)
    (f := fun i => Complex.normSq (transform r s (R *ᵥ u) (R *ᵥ v) i))
    (fun i _ => Complex.normSq_nonneg _) (mem_univ 1)
  apply Complex.normSq_eq_zero.mp
  exact le_antisymm (by simpa [weight,h] using y.trans b) (Complex.normSq_nonneg _)

theorem transferTwo (o : Observable R) (h : ∀ k, input F G k + input F G (p*k) = 0) :
    output F G R 1 + output F G R p = 0 := by
  have a := vanish (u:=tensor F) (v:=tensor G)
    (r:=tensor F+permute p (tensor F)) (s:=tensor G+permute p (tensor G))
    o (fun k => by rw [shift]; exact h k)
  rw [shift,mul_one] at a
  exact a

theorem transferThree (o : Observable R)
    (h : ∀ k, input F G k + input F G (p*k) + input F G (q*k) = 0) :
    output F G R 1 + output F G R p + output F G R q = 0 := by
  have a := vanish (u:=tensor F) (v:=tensor G)
    (r:=tensor F+permute p (tensor F)+permute q (tensor F))
    (s:=tensor G+permute p (tensor G)+permute q (tensor G))
    o (fun k => by rw [shiftThree]; exact h k)
  rw [shiftThree,mul_one,mul_one] at a
  exact a

end ClockNetwork.SparseCycle
