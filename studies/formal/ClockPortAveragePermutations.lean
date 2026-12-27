import Formal.ClockPortAveragePolarize

/-!
The symmetric sum of rank-one operators commutes with an invariant test. Tensor products of the computational basis vectors give every coordinate of the many-port space.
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

def permute (p : Equiv.Perm I) (x : (I → X) → ℂ) (u : I → X) := x (u ∘ p.symm)

omit [Fintype I] [Fintype X] in
theorem unchanged (x : (I → X) → ℂ) : permute 1 x = x := rfl

omit [Fintype I] [Fintype X] in
theorem compose (p q : Equiv.Perm I) (u : (I → X) → ℂ) :
    permute p (permute q u) = permute (q*p) u := rfl

omit [Fintype X] in
theorem product (p : Equiv.Perm I) (F : I → X → ℂ) :
    permute p (tensor F) = tensor (F ∘ p) := by
  funext x
  simpa [permute,tensor] using (Equiv.prod_comp p (fun i => F i (x (p.symm i)))).symm

def kernel (r s : (I → X) → ℂ) : Mat (I → X) :=
  ∑ p : Equiv.Perm I, Matrix.vecMulVec (permute p r) (star (permute p s))

theorem pure (h : Fixed (group X I) R) (F G : I → X → ℂ) :
    Commute (kernel (tensor F) (tensor G)) R := by
  have e : kernel (tensor F) (tensor G) = sym (fun i => Matrix.vecMulVec (F i) (star (G i))) := by
    apply sum_congr rfl
    intro p _
    ext x y
    simp only [product,Matrix.vecMulVec_apply,Pi.star_apply,Complex.star_def,tensor,
      RayFrame.joint,Function.comp_apply,map_prod,prod_mul_distrib]
  rw [e]
  exact symmetric h _

omit [Fintype X] in
theorem column (u : I → X) : tensor (fun i => LateSign.ket (u i)) = LateSign.ket u := by
  funext x
  by_cases e : x=u
  · subst x
    simp [tensor,LateSign.ket]
  obtain ⟨i,h⟩ := Function.ne_iff.mp e
  change (∏ j, LateSign.ket (u j) (x j)) = if x=u then (1:ℂ) else 0
  rw [if_neg e]
  exact prod_eq_zero (mem_univ i) (by simp [LateSign.ket,h])

end ClockNetwork.PortAverage
