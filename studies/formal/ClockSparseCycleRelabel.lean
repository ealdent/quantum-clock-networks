import Formal.ClockSparseCycleDetectors

/-!
Conjugating a port permutation transports the cycle product and the support condition. This permits arbitrary labelling of the dates.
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
variable {S : ℝ}


structure Isolated (F : I → X → ℂ) (p : Equiv.Perm I) : Prop where
  distinct : p ≠ p⁻¹
  only : ∀ l, l ≠ p → l ≠ p⁻¹ → (loopValue l F).im = 0

theorem change (F : I → X → ℂ) (p σ : Equiv.Perm I) :
    loopValue (MulAut.conj σ p) F = loopValue p (F ∘ σ) := by
  rw [loopValue,loopValue,← Equiv.prod_comp σ (fun i => dot (F (MulAut.conj σ p i)) (F i))]
  simp only [MulAut.conj_apply,Equiv.Perm.mul_apply,Equiv.Perm.inv_apply_self,Function.comp_apply]

theorem Isolated.relabel {σ : Equiv.Perm I} (h : Isolated (F ∘ σ) p) :
    Isolated F (MulAut.conj σ p) := by
  constructor
  · rw [← map_inv]
    exact (MulAut.conj σ).injective.ne h.distinct
  · intro l
    obtain ⟨k,rfl⟩ := (MulAut.conj σ).surjective l
    rw [← map_inv,change]
    exact fun a b => h.only k (fun y => a (congrArg _ y)) (fun y => b (congrArg _ y))

theorem Isolated.sparse (h : Isolated F p) (k : Mirror F G) :
    Sparse (input F G) p p⁻¹ (amplitude F p) :=
  support k h.distinct (mul_inv_cancel p) h.only

omit [Fintype I] [Fintype X] in
theorem squared (h : p ≠ p⁻¹) : 1 ≠ p*p := by
  intro k
  exact h (inv_eq_of_mul_eq_one_right k.symm).symm

end ClockNetwork.SparseCycle
